#!/usr/bin/env bash
# Run from any directory; validate a committed revision, not the working tree.
# External Racket deps come from configured/default catalogs; no Catalog writes.
set -euo pipefail
root=$(git -C "$(dirname "$0")" rev-parse --show-toplevel)
rev=$(git -C "$root" rev-parse "${1:-HEAD}^{commit}")
scratch=$(mktemp -d "${TMPDIR:-/tmp}/pre-racket-packages.XXXXXXXX")
trap 'rm -rf "$scratch"' EXIT
unset PLTCOLLECTS
mkdir -p "$scratch"/{sources,run}
git -C "$root" archive "$rev" pkgs | tar -x -C "$scratch/sources"
git -C "$root" archive "$rev" benchmarks | tar -x -C "$scratch/run"
stage=$scratch/sources/pkgs
cd "$scratch/run"
printf 'Testing %s\n' "$rev"
racket --version
wat2wasm --version
wasm-validate --version
wasm-interp --version

smoke() {
  local lang
  for lang in pre-racket pre-racket/base pre-racket/kernel; do
    {
      printf '#lang %s\n' "$lang"
      printf '(: answer (→ i32))\n(define (answer) 42)\n(provide answer)\n'
    } > smoke.rkt
    racket smoke.rkt > smoke.wat
    wat2wasm smoke.wat -o smoke.wasm
    wasm-validate smoke.wasm
    wasm-interp smoke.wasm --run-all-exports | grep -Fx 'answer() => i32:42'
  done
  racket -e '(require pre-racket pre-racket/eval pre-racket/wat pre-racket/wasm-ir)
             (unless (procedure? compile-pre-racket) (error "compiler API missing"))'
}

# Library only: no test package, no umbrella, and no source path.
export PLTUSERHOME=$scratch/lib-home
raco pkg install --scope user --copy "$stage/pre-racket-lib"
mv "$scratch/sources" "$scratch/hidden-sources"
smoke
for pkg in pre-racket-test pre-racket-doc; do
  if racket -e "(collection-path \"$pkg\")" >/dev/null 2>&1; then
    echo "Unexpected collection in lib-only installation: $pkg" >&2
    exit 1
  fi
done
mv "$scratch/hidden-sources" "$scratch/sources"

# Test plus library: use an installed copy and poison neither CWD nor collection paths.
export PLTUSERHOME=$scratch/test-home
raco pkg install --scope user --auto --copy "$stage/pre-racket-lib" "$stage/pre-racket-test"
mv "$scratch/sources" "$scratch/hidden-sources"
raco setup -D --check-pkg-deps --pkgs pre-racket-lib pre-racket-test
fixture=$(racket -e '(display (build-path (collection-path "pre-racket-test") "examples"))')
case "$fixture" in "$PLTUSERHOME"/*) ;; *) echo "Fixture is not installed: $fixture" >&2; exit 1;; esac
raco pre-racket-examples --check
mkdir empty
if raco pre-racket-examples --check --examples-dir empty; then
  echo "An empty snapshot set passed" >&2
  exit 1
fi
if raco pre-racket-examples; then
  echo "Regeneration without an explicit directory passed" >&2
  exit 1
fi
cp -R "$fixture" scratch-examples
raco pre-racket-examples --examples-dir scratch-examples
diff -r "$fixture/wat" scratch-examples/wat
PRE_RACKET_REQUIRE_WABT=1 raco test -j 5 -p pre-racket-test | tee "$scratch/strict.log"
# The split must not silently omit test modules from the installed package.
test "$(grep -Ec '^raco test: .*[/]tests[/]' "$scratch/strict.log")" -ge 37
grep -Eq '^[1-9][0-9]* tests passed$' "$scratch/strict.log"

# The repository-only benchmark exercises libraries installed above, not
# relative imports into a checkout. Keep its checks separate from the package suite.
benchmark=benchmarks/linked-list-reverse/tests
python3 "$benchmark/gen_fixtures.py" --check
PRE_RACKET_REQUIRE_WABT=1 raco test "$benchmark/linked-list-reverse.rkt"
mv "$scratch/hidden-sources" "$scratch/sources"

# Umbrella, library, and Markdown: test the dependency contract from a package
# that declares only the umbrella among PreRacket dependencies.
export PLTUSERHOME=$scratch/docs-home
mkdir "$scratch/downstream"
cat >"$scratch/downstream/info.rkt" <<'RKT'
#lang info
(define deps '("base" "pre-racket"))
RKT
cat >"$scratch/downstream/main.rkt" <<'RKT'
#lang racket/base
(require pre-racket pre-racket/eval pre-racket/wat pre-racket/wasm-ir)
(provide compile-pre-racket)
RKT
raco pkg install --scope user --auto --copy \
  "$stage/pre-racket-lib" "$stage/pre-racket-doc" "$stage/pre-racket" "$scratch/downstream"
mv "$scratch/sources" "$scratch/hidden-sources"
raco setup --check-pkg-deps --pkgs pre-racket-lib pre-racket-doc pre-racket downstream
racket -l downstream
for name in README.markdown compiler-map.markdown; do
  guide=$(racket -e "(display (collection-file-path \"$name\" \"pre-racket-doc\"))")
  case "$guide" in "$PLTUSERHOME"/*) ;; *) echo "Guide is not installed: $guide" >&2; exit 1;; esac
  test -s "$guide"
  git -C "$root" show "$rev:pkgs/pre-racket-doc/$name" | cmp - "$guide"
  printf 'Installed Markdown guide: %s\n' "$name"
done
racket -e '(require setup/getinfo)
           (define info (get-info/full (collection-path "pre-racket-doc")))
           (unless (and (equal? (info (quote deps) (lambda () null)) (list "base"))
                        (null? (info (quote build-deps) (lambda () null)))
                        (null? (info (quote scribblings) (lambda () null))))
             (error "doc package unexpectedly declares extra dependencies or a rendered manual"))'
if find "$(racket -e '(display (collection-path "pre-racket-doc"))')" -name '*.scrbl' -print -quit | grep -q .; then
  echo "Unexpected Scribble source in installed guide" >&2
  exit 1
fi
smoke
if racket -e '(collection-path "pre-racket-test")' >/dev/null 2>&1; then
  echo "Umbrella unexpectedly installed the test collection" >&2
  exit 1
fi


# Linked lifecycle and old-root conflict (the second argument allows changing
# the migration baseline after this split). No Catalog is modified.
legacy=$(git -C "$root" rev-parse "${2:-23466acaff0f3a891a0b8558405601b0a2fb3654}^{commit}")
mkdir "$scratch/pre-racket"
git -C "$root" archive "$legacy" | tar -x -C "$scratch/pre-racket"
mv "$scratch/hidden-sources" "$scratch/sources"
export PLTUSERHOME=$scratch/link-home
raco pkg install --scope user --auto --link --no-setup "$scratch/pre-racket"
if raco pkg install --scope user --link --no-setup "$stage/pre-racket-lib"; then
  echo "A legacy root package did not conflict with the new collection" >&2
  exit 1
fi
raco pkg remove --scope user --no-setup pre-racket
raco pkg install --scope user --auto --link "$stage/pre-racket-lib"
smoke
raco pkg update --scope user --link "$stage/pre-racket-lib"
smoke
raco pkg remove --scope user --no-setup pre-racket-lib
if racket -e '(collection-path "pre-racket")' >/dev/null 2>&1; then
  echo "Collection still resolves after uninstall" >&2
  exit 1
fi
