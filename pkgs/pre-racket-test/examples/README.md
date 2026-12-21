# PreRacket v0.5 实例：从这里读

这份索引面向写 `#lang pre-racket/base` 的人。下面每一行都链接同一份可运行源码，不在文档中另抄一份。表格后另列**目前跑不了的理想写法**；它们不是已经承诺的语法。

## 建议顺序

| 顺序 | 程序 | 先看什么 |
| --- | --- | --- |
| 1 | [普通函数、资格与函数契约](function-contracts.rkt) | `→` 写普通函数，`∀`（或 `All`）写参数多态，`(∩ Reg Copy)` 明示传递与复制的约束；`Π` 给入口值起名字，两个返回值与它共享出口关系。内部 Boolean 照常使用 `boolean=?`；只在 Wasm 展示入口转成 i32。 |
| 2 | [标量精化](refine-scalar.rkt) | `Byte` → `ASCII` 的嵌套 `Refine`、签名和 `ann`、有符号分支窄化、卫生宏。读 `to-lower`：它不是靠类型转换避开溢出。 |
| 3 | [Box 的所有权生命周期](demo.rkt) | 新建、填入、借用、取出、释放；对比函数返回 `(Box i32)` 和返回 `(Values …)`。`Reg` 本身不赋予复制权。 |
| 4 | [批次检测与报告](batch-report.rkt) | 综合程序：两组固定三条读数，各自消费一只 Vector，共同借用一个装阈值的 Box。状态码的 Boolean 精化不参与搬运或释放资源。 |
| 5 | [宏与直接模块](module-quickstart/app.rkt) · [阈值校准库](module-sensor/app.rkt) | 前者在展开期读二进制常数、运行期调用另一个 Base 模块；后者跨模块转移一只 Box，库内部保留毫伏范围精化，入口只看到真实支持的 `(Box i32) → (Box i32)` 接口。 |
| 6 | [分片和窗口](slices-and-ranges.rkt) · [借用与遍历](views-and-borrowing.rkt) | 固定容量分片、借用中只读访问、遍历后释放；进阶阅读再看下面带 Nat 旧写法的几个例子。 |

### 按需继续读

- **结构、匹配与布局**：[结构体字段](struct-fields.rkt)、[订单定价](pattern-and-defines.rkt)、[有限状态](finite-types.rkt)、[空值与底层布局](niche-and-zst.rkt)、[异构列表与 apply](list-ops.rkt)。
- **就地更新与循环**：[列表反转和宏](in-place-reuse-and-macros.rkt)、[加权线性流水线](linear-pipeline.rkt)、[跨 sibling slice 更新](vector-slices.rkt)、[有固定容量的 TLV 缓冲区](vectors-and-tlv.rkt)。最后三个仍有下文标明的旧 Nat 桥写法。
- **数据解析**：[TLV 消费式与只读版本](tlv-decoder.rkt)、[拆成两个直接依赖的 TLV 解码器](module-tlv/app.rkt)。
- **只看核心或编译期模块**：[Kernel 对照例](kernel-core.rkt)刻意使用显式核心形式，不是 Base 推荐写法；[Racket 编译期 helper](for-syntax-helper/program.rkt)展示 `for-syntax` 的简化版本。

## 跑一遍

安装 `pre-racket-test`（它依赖 `pre-racket-lib`）和 WABT 后，任选上面的入口文件。例如：

```sh
examples=$(racket -e '(display (build-path (collection-path "pre-racket-test") "examples"))')
out=$(mktemp -d)
racket "$examples/batch-report.rkt" > "$out/app.wat"
wat2wasm "$out/app.wat" -o "$out/app.wasm"
wasm-validate "$out/app.wasm"
wasm-interp "$out/app.wasm" --run-all-exports
```

该例应输出 `batch-report-demo() => i32:24, i32:1, i32:0, i32:9`：总值 24 通过阈值，另一组未通过且返回 0。改跑 `function-contracts.rkt` 应得到 `70, 70, 1, 9`，改跑 `module-sensor/app.rkt` 应得到 `0, 1200, 3300`。后者需要与 `reading.rkt` 保持目录关系。

`raco pre-racket-examples --check` 校验 [wat/](wat/) 中的独立文件 WAT 快照。带相对 `require` 的目录例不进入该快照集合，由 [真实模块入口测试](../tests/public-two-file-modules.rkt)编译、链接并执行；[例子对照测试](../tests/examples.rkt)另比对 Path A 与 WABT。

## 想写但还跑不了

### 让公开模块真正拥有一个抽象类型

[阈值校准库](module-sensor/reading.rkt)的私有 `Millivolts` 只在库里成立。调用方不会拿到那个证明，也不能把运行期的 Box 误当成不透明类型。把库改成类似下面的设计，即使不导出构造器，当前也会被拒绝：

```racket
;; 设计对照，不是可执行示例。
#lang pre-racket/base
(provide cap)
(struct reading ([value : i32]) #:type-name Reading)
(: cap (→ Reading Reading))
(define (cap sample) sample)
```

实际诊断片段：`library nominal/struct declarations are out of scope in direct library imports`。现在可以：

1. 像校准例那样只在库内用普通精化，经现有 i32 或确切的一元 Box 接口传表示。这不提供跨模块名义身份。
2. 像 [单文件 TLV](tlv-decoder.rkt) 那样把名义类型和使用者留在同一 Base 模块；若要拆分计算，可像 [模块化 TLV](module-tlv/app.rkt) 那样只拆分标量操作。

以后值得审阅的是：允许库公开类型名、隐藏构造器，并用真实跨文件身份区分同表示的类型；不要把上述两种布局当成已有的不透明类型支持。

### 在新版关系中连接向量静态长度和运行下标

`Nat` 的静态索引和运行期 `i32` 不是同一种值。下面想把现行长度见证改为冻结规范里的显式桥，但桥尚未实现：

```racket
;; 设计对照，不是可执行示例。
(: read-first
   (∀ ([n : Nat])
      (Π ([len : (Refine ([k : i32]) (= (u32->nat k) n))]
          [items : (View (Vectorof i32 n 0))])
         i32)))
```

当前诊断片段：`Refine predicate: unsupported Phase 1 machine predicate`。先用下面任一办法：

1. 容量和范围固定时，写固定 `Vectorof` 或让迭代器提供合法下标，如 [分片和窗口](slices-and-ranges.rkt)，不用另传长度见证。
2. 确实需要抽象 Nat 时，暂保留旧写法 `(Refine [len : i32] (= len n))`，或复用带旧见证的内部 helper。[加权线性流水线](linear-pipeline.rkt)、[向量切片](vector-slices.rkt)和[基于向量的 TLV](vectors-and-tlv.rkt)上的旧谓词都是为 Nat 见证保留的，不推荐把它带进新的普通标量代码。

显式桥只是第一个缺口；当前依赖签名进入运行期关联时仍限单态，不能假设补桥等于能把 `∀` 与一般 `Π` 任意组合。机器字范围、下标和运行时检查边界保持不变。

### 其他阅读时容易混淆的地方

| 用法 | 目前的取舍 / 可审阅方向 |
| --- | --- |
| 普通别名和跨参数叫法 | 普通 `Refine` 的名字只绑定其谓词，不延伸到下一项。需要结果观察某个形参时写 `Π`，不把多个局部精化当成隐式共享上下文。 |
| 两种箭头、两种全称量词 | 不依赖入口名字时直接写 `→`；`Π` 留在输入/输出确实有关联的地方。这里保留 `All` 作为 `∀` 的别名，不另教一套规则。 |
| 资格和表示 | 函数的 `(∩ Reg Copy)` 说明可复制的寄存器类值。直接调用还受既有表示协议约束；泛型 struct 的旧 binder 仍用 `Word` 或现有 `Type`/`Copy`，不支持在该位置直接搬用资格交集。统一 binder 写法值得另外评估。 |
| 条件词法和表达式上下文 | Bool 和 i32 关系可用 `if`，但普通值别名不包含 scoped machine arithmetic 的全部运算。把外层分支直接写成 `(values flag (if flag 1 9))` 时，不要假设编译器总能跨合流恢复逐分支关系。 |
| 盒子状态、借用与下标 | `take`、`debox` 与借用结束标明所有权；`for/foldr` 的空 Vector 仍要释放。若未来增加更自然的“消费整个容器”表达，必须保留明确的销毁行为。现有多返回值也不是一等包。 |
| Predicate 与宏 | `for-syntax` 的 Racket helper 不运行于 Wasm；精化谓词不运行用户函数。不要把未实现的谓词 `let`、`make-predicate`、类型构造级逻辑片段或独立逻辑语言当作示例补丁。 |
| WAT 边界 | 内部函数照常用 Boolean、精化及线性类型。宿主入口只接收、返回现有协议的 i32；示例只在最外层转换状态，不把它伪装成语言内部类型限制。 |
