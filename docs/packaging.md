# Packages and installation

The repository root is not a Racket package or a collection.

| Package | Collection / purpose | Dependencies |
| --- | --- | --- |
| `pre-racket` | Empty umbrella, no collection of its own | Library and Markdown guide; the library is implied for downstream consumers |
| `pre-racket-lib` | The only owner of the `pre-racket` collection | Racket `base` |
| `pre-racket-doc` | `pre-racket-doc`, installable Markdown implementation/review guide | Racket `base` only |
| `pre-racket-test` | `pre-racket-test`, test suites, examples, WAT fixtures, and snapshot command | `base`, library, RackUnit; `compiler-lib` for `raco test` |

The library owns all three language readers and public compiler APIs.
Examples used by tests and the snapshot command live under the test package,
with no second copy and no dependency on a checkout. Root architecture notes,
experiments, and benchmarks are source-repository material, not installed
collections. The installed document entry point is located with
`racket -e '(displayln (collection-file-path "README.markdown" "pre-racket-doc"))'`.
There is no generated manual or Scribble dependency. Install the test package before running experiments/benchmarks
that use its test support.

## Local installation and migration

Run the commands from a checkout root. Substitute `--copy` for `--link` if
you want files installed independently of the checkout. Keep the four
package sources at the same revision.

```sh
raco pkg install --auto --link ./pkgs/pre-racket-lib ./pkgs/pre-racket-doc ./pkgs/pre-racket
raco pkg install --auto --link ./pkgs/pre-racket-test
raco setup --check-pkg-deps --pkgs pre-racket-lib pre-racket-doc pre-racket pre-racket-test
```

If an older root-package installation is present, first inspect
`raco pkg show --all` and `raco link --list`. Remove the old package using its
installed name (normally `raco pkg remove pre-racket`), or remove a manual
collection link using the old root path (`raco link --remove -n pre-racket /path/to/old/checkout`).
Upgrade dependent packages together rather than forcing conflicting collections.
Reinstall all desired sibling packages at the new revision. To roll back, remove
the split packages in dependency order (test and umbrella before doc and lib)
and reinstall the old root package from the previous revision.

The full copied-install smoke matrix is available as
`bash scripts/check-packages.sh HEAD` (Racket and WABT must be on `PATH`). It
runs from an isolated temporary directory against a committed revision.

## Snapshot checks and regeneration

`raco pre-racket-examples --check` checks the shipped example inventory and
all checked-in snapshots without writing to the package. Regeneration
requires `--examples-dir DIRECTORY`; use the checkout fixture directory
for intentional updates, or use a scratch copy to experiment. A directory
without example sources is an error, not a successful empty run.

```sh
PRE_RACKET_REQUIRE_WABT=1 raco test -j 5 -p pre-racket-test
raco pre-racket-examples --check
```

## Catalog mapping

A catalog should map each name to its own subdirectory at the same release
ref. For example, with `REV` replaced by the coordinated release ref:

- `https://github.com/NoahStoryM/pre-racket.git?path=pkgs/pre-racket#REV`
- `https://github.com/NoahStoryM/pre-racket.git?path=pkgs/pre-racket-lib#REV`
- `https://github.com/NoahStoryM/pre-racket.git?path=pkgs/pre-racket-doc#REV`
- `https://github.com/NoahStoryM/pre-racket.git?path=pkgs/pre-racket-test#REV`

These are proposed catalog source mappings, not a claim that registrations
have been changed.
