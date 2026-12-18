# PreRacket 的抽象屏障与独立重实现

[#138](https://github.com/NoahStoryM/pre-racket/issues/138) 第一阶段 · 讨论稿 · 2026-12-16 · 基线 [master @ d9554c1](https://github.com/NoahStoryM/pre-racket/tree/d9554c18307a448bb6748282bd203591c65928a3)

**首要建议是让检查器交出一份可以独立验收的结果。** 今天要改一个 `match`，开发者得知道 scrutinee 是否已经推断过、哪些事实要随绑定搬运、何时会重放 SSA 写入，以及复制表达式时要同步哪几张表。把这些知识收进“绑定一个已检查的结果”和“完成并核验一份 Checked IR”两个操作，比先规定多少层或多少行更能降低接手成本。

另有两条可并行推进的工作。语言设计上，用“拥有一段存储、改变其初始化状态、临时只读投影、按来源拆合”解释 Box 和 Slice，先在纸上统一规律。工程上，先让一位未读过原实现的开发者独立实现 Wasm 自尾调用消除，测量规范漏掉了什么，再把相同评估方法用于检查器。本文没有修改语义、代码或测试。

**阅读路径**　讨论语言看 `2–3，修改编译器看 `1、`4–5，接手具体实验看 `6–7。文中行号指基线，未加目录的实现文件默认在 `private/`。带“建议”的接口均未实现。

## 1. 从入口到结果

对照 [ARCHITECTURE.md](../../ARCHITECTURE.md)、[README](../../README.md)、[VISION](../../VISION.md)、CHANGELOG 的 Unreleased、#51、#56、#101、#121、#137 与下述源码和测试。以当前实现和可执行断言判定现状，RFC 只说明动机。此次是源码静态审计，环境没有 Racket 或 WABT，未运行套件或基准。以下反例中，已有拒绝测试与建议新增的故障注入分开标明。

```mermaid
flowchart TD
  L["#lang 的 module-begin"] --> X["展开和解析"]
  A["main.rkt 的编译 API"] --> X
  X --> J["有导入时隔离检查、改名、合并"]
  X --> C["check-module"]
  J --> C
  C --> D["重写后的定义和按身份索引的事实"]
  D --> E["Path A 抽象堆求值"]
  D --> W["Path C lowering"]
  W --> M["wasm-module"]
  M --> O["可选模块优化"]
  O --> T["WAT 序列化"]
  M --> T
```

这是数据流。库名必须在入口展开前准备，详情见下。下面是另一张图，用邻接表完整列出**直接文件依赖**，左边的文件 require 右边的文件。扫描 33 个入口、实现与工具文件的相对路径字面量，归一化 `../` 并合并相同文件的不同相位、子模块及 `only-in`，得到 106 条边。对这些边做递归栈检查未见环。点击文件可查看基线。表中 `p/` 代表 `private/`，省略扩展名。读者、命令注册和动态加载另列，测试、例子、宿主库不在图内。

| 文件 | 直接依赖 |
|---|---|
| [base](https://github.com/NoahStoryM/pre-racket/blob/d9554c18307a448bb6748282bd203591c65928a3/base.rkt) | p/language |
| [base/lang/reader](https://github.com/NoahStoryM/pre-racket/blob/d9554c18307a448bb6748282bd203591c65928a3/base/lang/reader.rkt) | — |
| [eval](https://github.com/NoahStoryM/pre-racket/blob/d9554c18307a448bb6748282bd203591c65928a3/eval.rkt) | p/eval |
| [info](https://github.com/NoahStoryM/pre-racket/blob/d9554c18307a448bb6748282bd203591c65928a3/info.rkt) | — |
| [kernel](https://github.com/NoahStoryM/pre-racket/blob/d9554c18307a448bb6748282bd203591c65928a3/kernel.rkt) | p/language |
| [kernel/lang/reader](https://github.com/NoahStoryM/pre-racket/blob/d9554c18307a448bb6748282bd203591c65928a3/kernel/lang/reader.rkt) | — |
| [lang/reader](https://github.com/NoahStoryM/pre-racket/blob/d9554c18307a448bb6748282bd203591c65928a3/lang/reader.rkt) | — |
| [main](https://github.com/NoahStoryM/pre-racket/blob/d9554c18307a448bb6748282bd203591c65928a3/main.rkt) | p/ast · p/check · p/link-core · p/lower · p/wasm-opt · p/wat · p/language · kernel · base · p/wasm-ir |
| [p/ast](https://github.com/NoahStoryM/pre-racket/blob/d9554c18307a448bb6748282bd203591c65928a3/private/ast.rkt) | p/refine · p/types · p/structs |
| [p/check](https://github.com/NoahStoryM/pre-racket/blob/d9554c18307a448bb6748282bd203591c65928a3/private/check.rkt) | p/ast · p/structs · p/refine · p/types · p/check/context · p/check/primitives · p/check/unify · p/check/match · p/check/bang · p/check/for · p/check/list · p/check/linearity |
| [p/check/bang](https://github.com/NoahStoryM/pre-racket/blob/d9554c18307a448bb6748282bd203591c65928a3/private/check/bang.rkt) | p/ast · p/refine · p/structs · p/types · p/check/context · p/check/unify · p/check/primitives |
| [p/check/context](https://github.com/NoahStoryM/pre-racket/blob/d9554c18307a448bb6748282bd203591c65928a3/private/check/context.rkt) | p/ast · p/structs · p/refine · p/types |
| [p/check/for](https://github.com/NoahStoryM/pre-racket/blob/d9554c18307a448bb6748282bd203591c65928a3/private/check/for.rkt) | p/ast · p/refine · p/types · p/check/context · p/check/unify |
| [p/check/linearity](https://github.com/NoahStoryM/pre-racket/blob/d9554c18307a448bb6748282bd203591c65928a3/private/check/linearity.rkt) | p/ast · p/structs · p/types |
| [p/check/list](https://github.com/NoahStoryM/pre-racket/blob/d9554c18307a448bb6748282bd203591c65928a3/private/check/list.rkt) | p/ast · p/types · p/check/context · p/check/primitives · p/check/unify |
| [p/check/match](https://github.com/NoahStoryM/pre-racket/blob/d9554c18307a448bb6748282bd203591c65928a3/private/check/match.rkt) | p/ast · p/refine · p/structs · p/types · p/check/context · p/check/unify |
| [p/check/primitives](https://github.com/NoahStoryM/pre-racket/blob/d9554c18307a448bb6748282bd203591c65928a3/private/check/primitives.rkt) | p/ast · p/structs · p/refine · p/types · p/check/context · p/check/unify |
| [p/check/unify](https://github.com/NoahStoryM/pre-racket/blob/d9554c18307a448bb6748282bd203591c65928a3/private/check/unify.rkt) | p/ast · p/refine · p/types · p/check/context |
| [p/eval](https://github.com/NoahStoryM/pre-racket/blob/d9554c18307a448bb6748282bd203591c65928a3/private/eval.rkt) | p/ast · p/check · p/structs · p/types |
| [p/examples-wat](https://github.com/NoahStoryM/pre-racket/blob/d9554c18307a448bb6748282bd203591c65928a3/private/examples-wat.rkt) | main |
| [p/expand](https://github.com/NoahStoryM/pre-racket/blob/d9554c18307a448bb6748282bd203591c65928a3/private/expand.rkt) | p/internal-define · p/structs · p/types |
| [p/internal-define](https://github.com/NoahStoryM/pre-racket/blob/d9554c18307a448bb6748282bd203591c65928a3/private/internal-define.rkt) | — |
| [p/language](https://github.com/NoahStoryM/pre-racket/blob/d9554c18307a448bb6748282bd203591c65928a3/private/language.rkt) | p/expand · p/wasm-ir · p/ast · p/check · p/link-core · p/lower · p/types · p/wasm-opt · p/wat |
| [p/link-core](https://github.com/NoahStoryM/pre-racket/blob/d9554c18307a448bb6748282bd203591c65928a3/private/link-core.rkt) | p/ast · p/check · p/check/primitives · p/lower · p/structs · p/types · p/wasm-ir · p/wasm-opt |
| [p/lower](https://github.com/NoahStoryM/pre-racket/blob/d9554c18307a448bb6748282bd203591c65928a3/private/lower.rkt) | p/ast · p/check · p/structs · p/types · p/wasm-ir · p/wasm-opt |
| [p/refine](https://github.com/NoahStoryM/pre-racket/blob/d9554c18307a448bb6748282bd203591c65928a3/private/refine.rkt) | p/types |
| [p/structs](https://github.com/NoahStoryM/pre-racket/blob/d9554c18307a448bb6748282bd203591c65928a3/private/structs.rkt) | p/types |
| [p/types](https://github.com/NoahStoryM/pre-racket/blob/d9554c18307a448bb6748282bd203591c65928a3/private/types.rkt) | — |
| [p/wasm-ir](https://github.com/NoahStoryM/pre-racket/blob/d9554c18307a448bb6748282bd203591c65928a3/private/wasm-ir.rkt) | — |
| [p/wasm-opt](https://github.com/NoahStoryM/pre-racket/blob/d9554c18307a448bb6748282bd203591c65928a3/private/wasm-opt.rkt) | p/wasm-ir |
| [p/wat](https://github.com/NoahStoryM/pre-racket/blob/d9554c18307a448bb6748282bd203591c65928a3/private/wat.rkt) | p/lower · p/wasm-ir |
| [wasm-ir](https://github.com/NoahStoryM/pre-racket/blob/d9554c18307a448bb6748282bd203591c65928a3/wasm-ir.rkt) | p/wasm-ir |
| [wat](https://github.com/NoahStoryM/pre-racket/blob/d9554c18307a448bb6748282bd203591c65928a3/wat.rkt) | p/wat |

- 三个 reader 分别选 `private/language`、`base`、`kernel`。`language.rkt:3–13,118–138,305–348,419ff` 把 prelude 放在隔离的子模块，编译驱动多在 phase 1；`main.rkt:32–78` 附接命名空间，剥离传入上下文，动态执行临时模块取得展开结果。`info.rkt` 注册 examples-wat 的 raco 子模块。主语言 reader 不经过根目录 `main.rkt`。
- `link-core.rkt:327–463` 先独立检查直接库，收集可见名，入口按导入 scheme 检查，按每个库自己的名字表重写，再检查合并程序。phase 0 相对路径读作 PreRacket 源，不能当宿主模块执行。phase 1 helper 则要正确刷新和登记依赖。重复检查保护不同性质，删除任一次都要先证明替代检查覆盖了什么。
- **同一参数未必代表同一优化路径。** `main.rkt` 的 `compile-pre-racket-wasm` 依据 allowed-exports 选择路径。直接 `lower-to-wasm` 将 opt? 传到 `lower-function` 并可再跑模块优化。`lower-linked-wasm` 总以 #f 降低，过滤导出后才可跑模块优化。即使没有库，显式 provide 也可触发后者。`lower.rkt:466,487,588,1027` 有局部优化开关。故“加一个 provide”值得专门比较结果与访存。此为控制流事实，尚未测到性能差异。
- **无静态环仍有回调。** `check.rkt` 把 infer 装入 ctx，`check/context.rkt:207` 通过 ctx-infer 回调，`check/for.rkt:70,428,870` 重新进入检查器。`check-ctx` 有 37 个可变字段。按源码中不同 `check-ctx-…` 名称计，for 直接涉及 11 种、unify 10 种、bang 9 种、match 8 种，linearity 为 0。此数仅指文本中的访问器名称，间接读写不计。独立性应看能否给组件构造小输入、能否发现违反契约的输出。

## 2. 自底向上构造语言

### 2.1 三种问题分开回答

| 问题 | 当前答案 | 不能据此推断 |
|---|---|---|
| 用户可以写什么 | kernel、base、main 是可见语法与入口策略。base 增加宏、别名、循环、写回和静态列表操作，main 另有宿主 API | kernel 的每个 AST 节点都在数学上不可再分 |
| 一个程序如何得到意义 | 值与返回通道、线性使用、控制流、存储状态、借用与静态证据共同决定 | 只用普通宏就能实现一切派生操作 |
| 机器如何执行 | A 用动态所有权和抽象堆，C 用栈槽、指针与固定线性内存 | 一个 i32 就是一个可复制值，或 Wasm 地址相等就能合并资源 |

**值先于存储。** `types.rkt:285–310,391–445,469–480,543–581` 把以下问题分开。`(List A B)` 是一个静态积，`(Values A B)` 是两个返回位置。二者可占相同槽数，却有不同的绑定、嵌套与消费规则。名义 struct 保留身份，和类型只拥有实际分支的负载。0 无值，1 有唯一值且可占零槽。有限 n 的紧凑表示避免构造 n 个单位分支；这种对应不自动授权改写所有模式和诊断。

**三个“可以”不同。** 可在词法域内复制或丢弃看 unrestricted-type?，可作为真正的 Copy 数据看 copyable-type?，能实例化 Copy 量词还要单 Word 且无 View。内部 Type/Word 在 kind-allows? 都走 Word 判断。可复制的双 i32 积不因此成为一字参数，View 也不能凭可重复读取就写回堆。`primitive-types` 中的 Word 示意签名不足以取代实际检查，`infer-heap-op` 与 `check-vector-payload!` 还处理可上栈的多槽负载。把描述表机械变成唯一判定器会缩小语言。

### 2.2 建议作为规范的最小资源操作

下表描述可观察的前后态，ρ 是规范里追踪的分配身份，非新增表面参数。先固定顺序求值和正常返回时线性资源恰用一次，再解释局部变形。无正常出口的路径无需伪造资源返回。

| 操作 | 必须保留的规律 | 现行机制 |
|---|---|---|
| ebox、put、take、debox | 新空槽 → 同一槽装入 A → 同一空槽及唯一 A → 释放空槽。释放满槽会遗失 A。空槽可再次初始化 | `check/primitives.rkt:32–42,881ff`，`eval.rkt` 的 require-empty!/require-full! |
| view、box-ref | 冻结外部所有者，读出投影，离开局部借用恢复所有者。不得带走局部借用或存入堆。接收 View 的函数可传回子 View | `check.rkt:833–865,1159ff`，`view-project` 对积和和类型递归、在句柄处停下、保留名义身份 |
| empty-vector、push、pop、drop | `Vectorof A f e ≡ Slice Root A f e`。push 在 f 写，(f,e) 变 (f+1,e−1)。pop 的见证是原 f，取 f−1。仅空 Root 可释放 | `check/primitives.rkt:439ff`，`check/bang.rkt`，`lower.rkt:1273ff` |
| vector-ref、vector-swap | 证明 0 ≤ i < f。前者经 View 返回投影，后者消耗旧所有者和新值，交还所有者和旧值 | 不允许复制线性元素；交换可作为更一般的局部取出再放回的候选特例 |
| split、append | 父暂不可用。左右子具有同一次新鲜 κ 与同一父 P，顺序确定，κ 不得逃逸。恢复时还需 eL=0 或 fR=0 | `check/context.rkt:682`、`check.rkt:1017ff`、`check/unify.rkt:38ff`、`check/primitives.rkt:724–879` |

若 m≤f，左右形状为 (m,0)、(f−m,e)。若 f≤m≤f+e，则为 (f,m−f)、(0,f+e−m)。m=f 时两式一致。合并后分量相加。**仅靠守恒不够**。一个满二元向量在 1 处分开，左边 pop 后是 (0,1)，右边仍是 (1,0)。总量没变、左右确为兄弟，合并却会把空洞说成已初始化。另一个反例是两个零容量根分配，即使后端不给它们分配字节也不能交换子片。前者检验形状，后者检验身份。

**静态证据分工。** Kind 限定合法实例和表示，Nat 是自然数索引（下界 0，无上界），Prov 追踪分裂来源，Refine 把实际 i32 见证与索引连接起来。`refine.rkt:23–43,148–149,376ff` 区分 signed 32 位和 Nat；证明 Γ∧¬目标 不可满足才返回 proved，有可满足分支为 refuted，预算或能力不足为 unknown。后两者不能通过静态义务。`unify-nat!` 还要决定未知量能否求解，`check-no-split-escape!` 检查结果和外层活值等，均不能交给纯算术证明器。扩大证明能力可能令旧拒绝程序通过，须按语言接受集变化审查。

### 2.3 Box 与 Slice 的统一到哪里为止

**建议先共享规范和状态转移测试。** 以“区间的独占权 + 初始化前缀 + 允许的访问方式”描述两者。长度一的满、空区间模拟 Box、EBox 的 put/take 往返。这个模型可以推出“读不转移所有权”“写入只能填空或交回旧值”“拆合保持每个元素恰有一个所有者”。它没有推出 Box 可以任意切片，或任意子片能释放，也不要求字节指针有唯一性。

| 候选 | 收益 | 不能免费得到的东西 | 决策 |
|---|---|---|---|
| 每个元素一个 Box | 复用槽语义 | 连续布局、一次分配、零拷贝拆合及无逐元素指针 | 不作为实现基线 |
| 所有 Box 编成容量一 Slice | 状态机复用 | 需证明无额外游标、来源、实例化与错误信息负担，且保留专用布局 | 只做纸面模拟 |
| 共享局部转移，分别管理分配与拆合 | 可以先统一普通调用和 ! 的判据，保留两种后端路径 | 需要验证参数求值、版本更新与失败位置 | 首选实验 |
| 引入任意区间、孔洞或一般化借用 | 能表达更复杂的局部更新 | 需要新的不相交、初始化和逃逸证明 | 独立语义提案，等真实程序需要 |

与 #56、#121 对接时，可先把 `take(put(e,x)) ≃ (e,x)` 和未修改子片的 `append(split(v,m)) ≃ v` 写成带前提的观察等价。仅比较合法输入、已求值参数及正常返回，保留来源、内容、后续释放权。不能据此交换操作数、消去会 trap 的 m 或假定地址可观察。这里没有宣称已形式证明。

## 3. 哪些工作可以交回 Racket

判断顺序是“需要看到什么信息才能正确改写”。只要语法和绑定就够，用卫生宏。需要整个定义序列，用带上下文的展开器。需要类型或路径事实，用检查中的派生规则。需要动态所有权或新证明规则，保留原生判断。最后才考虑是否值得保留特殊机器代码。

| 例子 | 当前证据与归属 | 建议与反例 |
|---|---|---|
| let、let*、let*-values、cond、and、or | `language.rkt` 的 prelude 子模块已使用 syntax-rules。没有单独的 prelude.rkt | 保持宏。测试遮蔽、短路、只求值一次和源位置。不要重复迁移 |
| 内部 define、define-values、局部冒号 | `expand.rkt:392–506` 追踪 pending-annots，生成 ann。`internal-define.rkt` 单独处理无注解单名及错误归属 | 先共用“给 RHS 带上注解及来源”构造器，声明匹配、重复及悬空错误留在序列遍历。逐个宏无法得知随后所有声明 |
| ann、函数签名、循环不变量 | `ast.rkt:294–298` 用 normalize-value-type。`check.rkt:652–662` 下传 expected，保留数值与布尔事实，并关闭尾循环上下文 | ann 并非任意透明包装。`tests/internal-define.rkt:580` 和 `tests/slice1a.rkt:344–355` 明确拒绝多返回和空 Values 注解。签名、多态绑定、循环返回通道不应统一塞进 ann |
| split 和 named-let | split-at-expr? 只认直接 call/inst-call。named-let 的名字有尾位置与实例化限制 | 测试添加包装后 κ 作用域和尾位置是否改变。扩展可接受语法另议 |
| 静态 List、apply、for、复杂 match | `check/list.rkt` 展开已知形状，`check.rkt` 处理 apply，`check/for.rkt:852–878` 生成 named-let 并复核，`check/match.rkt` 构造决策树 | 可先将已解析的类型形状交给小型构造器。普通宏看不到被丢弃元素是否 Copy、循环证据是否逃逸、模式是否穷尽 |
| set!、! 操作 | `check/bang.rkt` 产生新版本，`check/unify.rkt` 合流。box-set!、vector-set! 丢弃旧值需 Copy 检查 | 共享取放规则，保留“写回哪个绑定”的独立判断。直接宏替换成普通调用会丢失分支后的版本 |
| swap、peek、字段操作、not、void | 语义可由更小的组合给出，当前有专门检查和 lowering | 先写参考展开做差分。swap 先按序绑定 b 与 x，再 take b、put 空槽与 x、返回新盒和旧值。peek 可 take 后原样 put 并交回副本，需满足其 Copy 限制。字段更新需保留其他线性字段。只有结果、拒绝域、求值顺序一致才谈快路径 |

**Racket 的责任**包括 syntax 对象、作用域、definition context、transformer 应用、phase 分离与宿主依赖加载。`expand.rkt:33–55,176–206` 已使用 syntax-local-value、syntax-local-apply-transformer、bound-identifier=? 等。**PreRacket 的责任**包括限制宿主运行时绑定渗入、目标 binder 身份、tier 可用性、诊断归属、目标模块可见性、所有权和类型规则。把所有语法转 datum 再重建会丢失区分同名标识符所需的信息。把所有目标代码交给宿主 local-expand 则要先解释目标绑定和阶段协议。

与 #101 保持宿主和目标的分工。对 #137 的具体建议是把 Slice A 的产物定为每种语法“最早可安全消去的位置 + 一个不可越过的反例”，Slice B 先验证现有 ann 覆盖面，Slice C 优先普通语法，Slice D 复用下节边界。无需为此开放用户自定义的类型检查插件。

## 4. 候选屏障与替换成本

以下按客户需要的知识划分。接口列给出建议的最小操作或沿用的定义。末列写出独立重做还缺的验证，低、中、高指预计涉及的语义与调用者范围，并非工期。测试名均相对 `tests/`，省略 .rkt。

| 职责与客户需要的操作 | 隐藏什么，当前谁越过边界 | 必保行为、现有依据与还缺什么 |
|---|---|---|
| 展开服务。两入口调用 expand-module，给 tier、导入名、带位置 forms，取得已消歧语法与加载依赖 | 隐藏命名空间与 phase。main 和 language 各自编排，expand 还读 structs、types | 宏卫生、helper 新鲜度、报错位置与次数。macros、procedural-macros、compile-time-modules。中，缺两入口共享的绑定与诊断样本 |
| 解析与重命名。parse-module 产生 program，链接只请求重命名自由调用目标 | `ast.rkt:28–43` 的 raw-inst-arg 捕获环境，`link-core:199–265` 遍历具体表达式；check 的 apply-rewrites 又有另一套遍历 | 局部遮蔽、来源、调用次序及新节点覆盖。core-surface、public-two-file-modules。中，缺逐构造子改名用例。不要让链接器了解 SSA |
| 类型代数与名义声明。规范化、实例化、代换、投影、值/通道分类 | types 同管保留名、别名、线性式、布局和 builtin 描述。`structs.rkt:8,193–195` 把 scheme、action、offset 装进同一记录 | 名义不混淆、捕获规避、View 幂等、代换不越 sort。explicit-kinds、builtin-descriptors、view。高，缺小型类型生成器和规范化往返。先分离查询接口，保留现有数据 |
| 静态证明。客户只给有 sort 的 Γ 和目标，取三值结果 | 隐藏 DNF、区间、差分与预算。refine 仍识别 types 的 rigid、nat-unknown；ast 只为 s32-decode 引入 refine | refine、vector。中，缺独立有界枚举与 signed 边界交叉验证。可先抽出数值解释，避免解析器依赖整个证明器 |
| 求解未知量。fresh、resolve、unify、提交/清偿推迟义务 | context 持有 links 与 origin，unify 判断作用域、求解、子类型，甚至合流。primitives 也直接 prove | 新鲜性、不可越域、dead 与 unknown 分开。slice1-audit、refine、named-let。高，缺输入顺序置换、外层未知量捕获 κ 的负例矩阵 |
| 操作规则。传入已求值的类型、见证和结果需求，返回新资源形状、其他结果及义务 | `infer-vector-op` 与 `infer-bang-op` 分别判断 push/pop、Root、容量和 Copy；描述符不涵盖所有前提 | vector、set-bang、builtin-descriptors。中，缺普通与写回形式的成对拒绝测试。先共享一条转移，不发明描述所有操作的新语言 |
| 顺序、借用与合流。bind-checked、freeze、fork、join、退出作用域 | for、match、check 操纵 state-cell、extra-gamma-cell 及旁表。`join-branch-states!` 同时处理版本与分支事实 | 每个 RHS 检查一次，只有所有活路径都成立的事实能流出，冻结不可写，dead 不凭空消耗。match-writeback、view、for-loops。高，缺脱离 AST 的分支状态表 |
| 线性复核。对已完成定义检查 use、exit、merge | `check/linearity.rkt:18–80,112ff` 直接读版本归属、循环参数和匹配结果，却不需要 ctx | 保留首次消费定位、分支一致和正常出口无遗失。core、set-bang。中，缺直接构造坏版本流的测试。保留与推断分开的第二次遍历 |
| Checked IR。客户遍历定义、查询结果/可达性/已解分支/所需尺寸和导出 | eval、lower 解构六字段；check 的 checked-entry 又附带导出。重写靠表达式身份搬运数据 | diff、lower。高，缺完整构造子清单、必填条件和失败策略。优先只读查询与校验，不急于换树 |
| Path A。求值指定函数或受限导出，返回值、trap 或 fuel | `eval.rkt:19–24,90ff` 自有堆和 token，但共用类型、结构、Checked IR 与版本动作 | diff、view、vector。中，缺不经源码检查器构造的小型合法与非法轨迹。保留独立堆，避免与 C 共用地址算法 |
| 布局与目标限额。查询 slots、storage、offset、stride、可分配总量 | `types:507–576` 与 structs 计算布局，`check/primitives:294–327` 内嵌 65532，lower 从槽数算偏移 | 0 与 1、单可居住和分支、无 View 存储、ZST、容量边界。slice1a、lower。中，缺逐类型的槽与字节对应表。先传一个固定目标描述 |
| 分配。请求指定大小的 alloc/free 及所需 Wasm 声明 | `lower:15–62,215–252` 混合收集大小、函数命名、bump 与按尺寸空闲链 | 首地址 4、单页、越界前 trap、仅空闲块覆盖首字、零尺寸无需分配。wasm、lower。中，缺独立请求序列与有界模型。分桶策略改变可能改变 OOM |
| lowering。给验证过的程序、布局和局部优化选项，产出 wasm-module | `lower-function` 同管局部槽、别名事实、融合、分支及机器指令，link-core 选择开关 | 顺序、trap、结果顺序和已约定的零访存。lower、wasm、examples。高，缺按操作手造 IR 以及显式 provide 前后的成本对照 |
| Wasm IR 与优化。给结构化模块，返回同接口模块 | `wasm-ir.rkt` 五种透明结构，body 仍是 S 表达式。wasm-opt 只依赖 wasm-ir，lower 自有死载入优化 | wasm-opt。低至中，缺指令子集、尾位置及未识别形态的保守规则。先做 `6 |
| 序列化。wasm-module->wat | `wat.rkt` 还为 emit-wat 引入 lower。外部 wat.rkt 再导出两者 | UTF-8 按字节转义、顺序、末尾换行及快照。lower:16–60、examples。低，缺手造模块的异常字节组合。保留兼容入口即可隔离 |
| 模块与链接。准备接口、解析外部引用、返回合并程序及导出选择 | link-core 同时知道 primitive-types、文件读取、AST、lower 和 optimize；两个驱动分别处理导出 | public-two-file-modules、box101-two-file、compile-time-modules。中，缺给定库接口表的纯链接测试。保留当前直接库限制、私名隔离、入口标量导出和库的特例，不扩展模块语义 |

## 5. 最值得先建立的两道屏障

### 5.1 沿实际程序追踪

**读两次，仍只拥有一个盒子。** [kernel-core.rkt](../../examples/kernel-core.rkt) 的 kernel-demo 用 ebox/put 创建两个盒子，把 b1 的投影传给 read-twice。`check.rkt` 在 view 内冻结外部绑定，`check/linearity.rkt:126ff` 临时从可用集合移走外部线性值。读出的 i32 可相加。`check.rkt:1159–1167` 在合一结束后再查退出类型，防止尚未解析的变量后来成为 View。A 可检查动态 token，C 可把读操作映射为载入。两者都不会独立证明“退出类型不含 View”。该例注释给出的预期结果是 (42 1 0 30)。

**取出一个元素再原位放回。** [vector-slices.rkt](../../examples/vector-slices.rkt) 的 add-to-box-at 令 m=i+1。由 i<f 与活切片容量界知 m≤f 且加一不溢出。左片 (m,0) 经 pop! 变 (i,1)，得到 Box，经 take!/put! 再得到 Box，push! 后左片恢复 (m,0)，满足合并条件。这里同时需要 κ、数值证明、旧版本消费和新版本绑定。`eval.rkt:448–501` 追踪父、左右身份和 split 状态；`lower.rkt:1205–1256` 计算子指针，append 仍按顺序计算两实参才丢掉右指针。后端能省掉合并检查，前提是前端从未接受来源错配或空洞。可独立测试的最小输入是 (p,f,e,m) 及左右操作序列，无需完整模块。

**一次带写回的匹配。** `check/match.rkt:619–648` 明确区分已检查的 scrutinee 与待检查决策树。重放前者会重复 SSA 合流；手工绑定又要转录 expr-vals、bool-facts、Γ 和 live 状态。`check.rkt` 的 if 和 `check/match.rkt:130–134` 都要提交 joined-state、joined-extra、branch-moves、with-locals。`linearity:112` 检查可用版本，`eval:668` 先算 body 再搬版本，`lower:740` 在正常路径追加局部复制。**语义要求**是所有活出口交还一致的资源且后续引用正确；**当前实现选择**是多处手动维护几张同步变化的表。

建议引入两个窄操作，先在 match 中试用，再看 for 是否真的需要同一个协议。

1. `bind-checked(result, binder, body)` 接收一次推断的结果及其值事实、来源、可达性与后继状态，按普通 let 的规则扩展作用域，只对 body 调用 infer，退出时收回局部事实。入口不接收可重放 RHS 的 thunk。保留源表达式供最终构树，不能再消费一次。
2. `join(pre, live-exits)` 只计算合流后的绑定、共同成立的事实及每条活边所需的版本映射。两个活出口中仅一边消费线性值应拒绝，仅一边有正常出口时沿用该边，全部无出口时结果 dead。版本局部声明和 moves 由一个提交点一次生成。保留类型求解器显式输入，不能把可变 links 当成分支私有快照。

先用现有 ctx 做适配，避免全量复制 37 个字段。若实验要求每个客户仍手动修补事实，就撤回这项抽象。另一方案是立即改成完整不可变状态传递，便于回放，但会同时触及推断、求解、错误顺序与循环，当前没有足够独立验收手段。

### 5.2 Checked IR 应交付什么

`check.rkt:66–76` 建四张 hasheq 表，逐定义 check-types 后调用 check-linearity。`apply-rewrites:1254ff` 可生成新的 expression，`check/context.rkt:688–702` 搬运四张表和临时 loop-param-types。`checked-module` 的六字段只有定义、操作和四表。version-owners 与循环参数类型是线性复核的输入，不能假定最终模块仍含它们。checked-entry 的导出集合也不能在重建六字段时被静默丢弃。

**一个可证伪的风险。** `check/bang.rkt` 对 drop-empty-vector! 排入容量义务并生成新 bang-op，`check.rkt:1170–1174` 记录已验证字节数。`lower.rkt:1456` 缺该键时默认 0，普通路径 `1664–1667` 却会尝试重算。若重写漏拷贝元数据，非空字节块的释放可能被省略。A 不读取 vector-sizes，返回值对拍也可能通过。这是故障注入假设，未发现可直接触发的合法源程序。现有复制逻辑正是在防止这种问题。

建议在最终重写后先建立只读门面，调试时验证以下契约。头两个版本仍可用原表，先不引入全局节点编号。

| 查询 | 有效结果及失败条件 | 独立负例 |
|---|---|---|
| definitions、operations、visible? | 名义操作和调用目标可解析，保留默认可见与显式导出的区别；具名内部求值另行处理 | 重建模块后错误公开库 helper |
| result-of、normal-exit? | 对需要读取结果的节点给出有序类型；dead 可以有已知形状。不能把无结果通道、未知形状、无正常出口合并 | 互换空 Values 与 dead，或用结构相等的新节点替代旧键 |
| arms-of | 对需要解析的 match，分支绑定与最终 body 一致，空分支合法场景单列。先清查 raw-arms 回退再收紧 | 让 resolved 分支仍指向重写前的版本 |
| bytes-of | 对可达的分配与释放义务必须存在经验证的大小，显式 0 有效，缺失应报内部错误；不要求死代码有容量 | 删掉非零释放键、误标 ZST、交换不同 stride 的大小 |
| version-use、origin | 定义支配使用，活边复制来源可用，借用不跨域，错误保留原始位置。临时证据在丢弃前验证 | 删一条合流 move、复用已消费源、让局部 κ 进入外层 |

客户只依赖这些问题的答案。选择继续旁表、换成带注解的树或稳定 ID，属于后续表示实验。新树可消除身份同步，但会复制语法结构，稳定 ID 易比较却必须管理克隆与新鲜性。应先用“复制整份程序并按新身份重建关系，观察完全相同”的测试决定是否值得承担迁移。

### 5.3 如何知道验证真的独立

| 证据 | 能发现 | 不能单独证明 |
|---|---|---|
| 手写源码正反例、错误类别和主位置 | 语法、绑定、tier、接受域和拒绝原因漂移 | 通过的程序都安全 |
| 小规模枚举模型 | 长度 0–4 的布尔初始化序列，独立枚举切点、push/pop、兄弟与非兄弟重组，按是否仍为前缀判定。给算术变量显式小区间后穷举 Γ 与目标 | 有限范围外的算术、递归或所有新鲜性。不能用截断域中的无反例宣称全域成立 |
| A 与 C、C 开关优化 | `tests/diff.rkt:3–16` 比较共同支持的零参数标量导出，按新实例观察有序 i32 位型和 trap。A 特意忽略 dead 表，可发现错误跳过求值 | 共享展开、类型、已重写程序、分支和部分导出规则。A 的 ownership/leak/arity 是报警，fuel 耗尽无结论；固定页 OOM 单测 |
| 手造 Wasm IR、WABT、指令计数与快照 | 绕开前端检查控制流、有效性、访存、分配和输出格式 | 源语言线性定理。两个错误实现也可能给出相同文本 |

### 5.4 目标依赖方向（建议）

```mermaid
flowchart TD
  H["两个宿主入口"] --> F["展开、接口解析、链接与检查"]
  F --> B["已检查绑定与分支合流"]
  B --> R["资源转移与类型查询"]
  R --> Q["带变量类别的算术义务"]
  R --> P["固定目标布局查询"]
  F --> K["Checked IR 构造与校验"]
  A["独立求值器"] --> K
  C["Wasm lowering"] --> K
  C --> P
  C --> W["Wasm IR"]
  O["模块优化"] --> W
  T["WAT 序列化"] --> W
```

箭头表示依赖。宿主驱动负责按顺序调用展开、链接、检查与所选消费者，图中省略驱动对消费者的调用。Checked IR 的词汇由生产者和两个消费者共同需要的观察决定，不依赖检查器内部上下文。类型与布局共享最小类型形状，布局不调用求解器。链接结果带导出选择，链接本身不决定优化。解释器只读逻辑事实，不借用后端布局验证所有权。

另一种方案是把所有派生形式编成一个极小且完全显式的核心，再由 A 和 C 解释它。它适合长期证明，但立即抹掉来源、原始 match 或资源操作信息，会让诊断、融合和差分定位更困难。建议先按操作记录“参考展开 + 可选专用节点 + 等价试验”，等第二个消费者真正需要稳定的核心格式时再考虑序列化或版本化。

## 6. 首次独立重实现实验

**选择 Wasm 自尾调用消除这一趟。** `wasm-opt.rkt:151–244,458–461` 位于优化局部变量之前，目前是私有函数。只需一个 wasm-func，输入可手造，不必先重做前端。序列化更容易但主要检验格式。先换求解器则会把证明强度、unknown 行为和接受域变化混入实验。此次建议先检验能否把带控制流和局部状态的真实算法交给另一位开发者。

### 单独交给实现者的任务卡

只提供本小节、wasm-ir 的结构定义、手写正反例与测试驱动。旧实现、旧输出与后续差分集由评审方保留。先在测试侧接入候选函数，不改公开 API。

- 输入为良构的结构化 Wasm 函数，输出保持 id、参数顺序与类型、完整结果向量及外部可观察效应。仅针对当前生成器的指令子集。数值局部索引、数值分支深度、匿名参数或局部、不能可靠识别的控制结构保守跳过。不得捕获现有标签。
- 当且仅当调用自身的结果直接构成本次函数的完整返回，才可改为栈深固定的迭代。覆盖函数末尾、尾位置且结果向量相等的 if/block/loop 内末尾、紧接 return、紧接向相应尾 block 的 br。标签按最近绑定解析，跳回 loop 不等于返回。保留非尾调用、互递归、只产生部分结果的尾块。
- 实参先按原顺序全部求值，再同时替换形参。新一轮中每个可能先读后写的非参数局部必须看到该类型的零值。不得改变内存、global 写入、trap 前缀或多结果顺序。不能依赖后续 peephole 修复语义。
- 最小判例包括交换两个形参的倒计时、第一轮写局部第二轮未写即读应得 0、同名嵌套标签、双结果只由块贡献最后一项、无结果函数、调用后加一、互递归、带数值 br_table、已有同名尾循环标签。手造带可读 global 的包装导出，检验实参副作用顺序。无合格调用的函数保持不变。

### 评审者的验收

1. 独立实现者先交规范疑问。评审者记录每条必须偷看旧代码才能回答的问题，补任务卡后重试。不要把旧实现当唯一真值。
2. 手造 IR 对比原函数、旧 pass、新 pass，再分别接上未变的局部优化。每份均 wat2wasm、wasm-validate，浅递归逐项比较 wasm-interp 结果与 trap。深递归只要求优化版通过 `tests/wasm-opt.rkt:634` 的 20,000 次案例，不能拿未优化的栈溢出当语义差异。另跑 :411、:589、:602、:652、:668 的结构和差分用例。
3. 固定种子生成有界嵌套 if、block、loop 和多结果，保存最小失败 IR。故意引入“漏清局部”“顺序覆盖参数”“把 loop 分支当返回”三个变体，测试应全部发现。若新旧分歧，按手算语义裁定，单列基线缺陷。
4. **建议门槛，非实测。** 同机固定 Racket/WABT 版本与输入集，预热 5 次，交替跑 30 批，批内重复至至少 100 ms，分别测 pass 时间、编译总时间、二进制字节数、局部数及深递归完成性。报告中位数和 p95。任一必消尾调用残留、语义差异、无效模块或深递归失败均阻断。pass 中位数慢超过 10% 或总 Wasm 字节增长超过 2% 时重测并解释，未批准不替换。不得靠删快照掩盖变化。
5. 先保留旧 pass 作对照，比较通过才单独切换。回退只换接线。若规范没有封住差异，实验仍有价值，先提交规范缺口。

## 7. 可逐次回退的路线

采用 #138 的三类变更。I 表示维持既有契约的实现变更，A 表示抽象边界变化，S 表示语义演化。新增测试或文档可先独立审查。每一行是一项可停止的实验，先加观察与适配，再迁一个客户，最后才考虑删除旧路径。

| 次序及类别 | 允许改动 | 明确保留 | 退出条件与撤回点 |
|---|---|---|---|
| 0 基线 | 仅测试和说明。记录两入口、tier、显式 provide、优化开关的有效组合；隔离手造 IR | 所有实现和快照 | 区分既有差异与新回归。无 WABT 标为未验证，不能报 C 通过 |
| 1 I 独立试写，可与 2 并行 | 测试侧适配和 wasm-opt 的私有 pass 接线 | lower、第二趟优化、序列化、源语言 | 按 `6 验收；失败保留旧实现 |
| 2 A 交付检查结果 | check/context 与 check 的只读查询、调试校验和坏 IR 用例。先迁 lower 中一个 bytes-of 客户，再单独迁 eval 读取 | 六字段兼容、推断、分配算法、A 不依赖 dead 的独立性 | 区分缺键与 0，克隆后等价，坏 IR 在边界失败。先旁路运行校验，若有合法例外先明确契约 |
| 3 A 已检查绑定 | check、check/match 先抽一次绑定提交；验证后再尝试 for | 不动匹配决策算法、类型语言、SSA 输出约定、A/C | 每个带写回 scrutinee 推断一次，比较来源、结果、版本关系。失败退回原分支 |
| 4 A 合流与资源规则，分两个评审 | 先由 unify、context、check 与 match 共享合流提交；再让 primitives 与 bang 共用一条 push 转移 | 独立线性复核、κ 与求解预算、后端 | 分支与前缀小模型通过，普通/! 成对正反例一致。只切回试验客户 |
| 5 A 固定目标边界 | types、structs、primitives、lower 逐个改用同一布局与限额查询。分配器独立请求测试另做 | 一页、起点 4、分桶、现有 WAT 和错误类别 | stride=4 时 cap 16383/16384，stride=8 时 8191/8192，ZST 的 2³¹−1/2³¹，另测 cap=0。前者各为容量判据的通过/拒绝边界。比较分配顺序和 OOM |
| 6 A 驱动与链接 | main、language、link-core 共享“已检查程序 + 导出选择 + 优化选项”交付协议。wat 的兼容包装单独迁 | 相位、helper 刷新、库隔离、合并复核和现有两种优化路径 | 双入口同一可见集合，私名碰撞、宏副作用次数、缓存刷新、WAT 快照通过。优化路径统一另行测量 |
| 并行 #137 | 先补标注迁移矩阵，再改 language/expand/internal-define 的 RHS 构造 | ann 的值域、尾位置、直接 split、报错位置 | 每条改写都有遮蔽、拒绝、求值一次和位置对照。移不动的留在原层 |
| S 单列 | 多返回 ann、新的区间原语、改变证明接受域、放宽导入限制或改变可观察 OOM 行为 | 不混入上述替换 | 单独陈述新语义、兼容、反例与成本，经设计讨论再排期 |

**统一回归方式。** 在已链接包且工具齐全的同一环境内，对基线和候选各跑以下命令，保存版本、种子、失败集及快照差异。独立 pass 的直接测试驱动属未来工作。

```sh
PRE_RACKET_REQUIRE_WABT=1 raco test -j 5 tests/
raco pre-racket-examples --check
```

**判断是否真的降低认知复杂度。** 每轮交接时让未读旧实现者写出所需输入、不变量、失败分类和一个会击穿错误实现的例子。记录必须额外打开哪些私有模块、为何打开、能否用手造输入替代完整编译、哪些错误变体逃过测试。若一个新接口仍要求客户了解原来的旁表同步次序，就没有建立屏障。若一个组件已经可独立替换，就停在那里。

建议本轮只讨论三个问题。是否接受“共享资源规律，保留不同物理实现”，是否将 Checked IR 的可验证交付列为检查器首项工作，以及是否用自尾调用实验检验交接方法。其余步骤可根据这三项结果重排。
