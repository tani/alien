# Isabelle/HOL 版の clean

Isabelle2025-2、GHC、Cabal を使う。次のコマンドで HOL セッションを
検査し、`export_code` の出力を Haskell としてコンパイルする。

```sh
Isabelle/build.sh
.clean-cache/isabelle/clean-isabelle FILE.ndjson
```

`build.sh` の第一引数で出力先を指定できる。既定の出力先は
`.clean-cache/isabelle/`。生成ソースはその下の `generated/` に
置かれる。ビルド中に HOL のスモークテストと生成版の実行を行う。

`Lean_Syntax` と `Lean_Level` が項と宇宙を定義する。
`Lean_Eval` の再帰実行器は、型合成・変換・弱頭簡約が互いの結果を
要求する処理に使う。環境には Isabelle の赤黒木による写像を使う。
`Lean_Inductive`、`Lean_Recursor`、`Lean_Inductive_Block` は
帰納型の型と計算規則を検査・生成する。Haskell の実行入口は
既存の NDJSON デコーダと依存順序を利用し、各宣言を生成版に渡す。

現在は移植中。入れ子の帰納型の展開・復元と、recursor の構造体
イータおよび K による計算規則が残っている。全コーパスでの検証は
それらを接続してから行う。
