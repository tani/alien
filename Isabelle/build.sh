#!/usr/bin/env bash
set -euo pipefail

here=$(cd -- "$(dirname -- "$0")" && pwd)
output=${1:-"$here/../.clean-cache/isabelle"}
mkdir -p -- "$output/generated" "$output/smoke-objects" "$output/checker-objects"
output=$(cd -- "$output" && pwd)

"${ISABELLE:-isabelle}" build -D "$here"
"${ISABELLE:-isabelle}" export -n -d "$here" -x '*:code/**' -O "$output/generated" Clean_Lean

module=$(find "$output/generated" -name Clean_Isabelle.hs -print -quit)
test -n "$module"
module_dir=$(dirname -- "$module")
ghc=${GHC:-ghc}
cabal=${CABAL:-cabal}
"$ghc" -O1 -outputdir "$output/smoke-objects" -i"$module_dir" \
  -o "$output/smoke" "$here/test/Smoke.hs"
"$output/smoke"

cd -- "$here/.."
"$cabal" build --with-compiler="$ghc" lib:clean
"$cabal" exec -- "$ghc" -O1 --make -package clean -package text -package bytestring \
  -outputdir "$output/checker-objects" -i"$module_dir" \
  -o "$output/clean-isabelle" "$here/Main.hs"
