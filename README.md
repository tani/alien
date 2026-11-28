# clean

Lean 4.35.0 の宣言を再検査する Literate Haskell のカーネル。
カーネルの説明と実装は `.lhs` にある。読み順は
[項と束縛](src/Clean/Syntax.lhs)、[宇宙](src/Clean/Level.lhs)、
[型検査](src/Clean/Kernel.lhs)、[宣言](src/Clean/Declaration.lhs)、
[入力形式](src/Clean/Export.lhs)。
参照した上流コードと利用条件は [NOTICE](NOTICE) を参照。

## 実行

GHC 9.10.3 と Cabal 3.14.2.0 を使う。

```sh
cabal build
cabal run clean -- FILE.ndjson
cabal test
```

終了コードは受理が `0`、拒否が `1`、未対応の形式または機能が `2`。

## コーパス

```sh
clean_bin=$(cabal list-bin exe:clean)
python3 test/corpus.py --clean "$clean_bin" --profile arena
python3 test/corpus.py --clean "$clean_bin" --profile lean
```

Arena の通常回帰は固定アーカイブのチェックサムを検証する。
差分テストには Elan の `leanprover/lean4:v4.35.0` が必要で、同梱
`leanexport` と `leanchecker` を使う。`perf` と `mathlib` は
別枠のプロファイル。ダウンロードと輸出は `.clean-cache/` に置く。
テスト結果が示す範囲は実行した入力に限られる。

## Arena の計測

`-farena` で LLVM バックエンドと GC の設定 `-H256m` を有効にする。
GHC 9.10.3 で試した LLVM は 15.0.7。`opt`、`llc`、`clang` を
`PATH` に置く。公式の Lean v4.35.0 と比較するときは、アーカイブが
キャッシュされた状態で両方を同じ並列数で実行する。

```sh
cabal build exe:clean -O2 -farena
clean_bin=$(cabal list-bin exe:clean -O2 -farena)
for profile in arena perf; do
  /usr/bin/time -p python3 test/corpus.py --clean "$clean_bin" --profile "$profile" --jobs 4
  /usr/bin/time -p python3 test/corpus.py --official --profile "$profile" --jobs 4
done
```

`arena` の170件と `perf` の23件の `real` をチェッカーごとに合計すると、
ダウンロード可能な193件を通す実測時間が得られる。
LLVM ツールのパスを明示する場合は、Cabal の `--ghc-options` で
それぞれ `-pgmlo`、`-pgmlc`、`-pgmlas` を渡す。
