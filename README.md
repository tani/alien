# klean

Lean 4 のカーネル型検査を Common Lisp (SBCL) で実装したチェッカー。`lean4export` 形式の NDJSON を読み、全宣言を検査し直す。

## ビルドとテスト

ASDF でビルドする。`asdf:make` が `program-op` で実行ファイル `build/klean` を書き出す。

```sh
sbcl --non-interactive --eval '(require :asdf)' --eval '(asdf:load-asd (truename "klean.asd"))' \
     --eval '(asdf:compile-system :klean)'
sbcl --dynamic-space-size 64GB --control-stack-size 64MB --non-interactive \
     --eval '(require :asdf)' --eval '(asdf:load-asd (truename "klean.asd"))' \
     --eval '(asdf:make :klean)'
```

コンパイルは別プロセスで先に済ませる。同じプロセスでコンパイルすると、ヒープに散らばったごみの跡がゼロページとして実行ファイルに保存され、実行ファイルが 120 MB から 800 MB 以上に膨らむ。さらに、読み込みで確保するメモリがそのページに重なって遅くなる。

ビルドした SBCL の実行時オプション (ヒープ 64 GB、制御スタック 64 MB) は実行ファイルに保存される。`make build` は上の 2 段階を実行する。

制御スタックの大きさは起動時間に直結する (SBCL は起動時にスタック全体に触れる)。1 GB だと起動だけで約 1 秒かかる。Std の検査に必要なのは 8 MB 以下である。スタックが溢れた宣言は「resource exhausted」として拒否されるので、健全性は保たれる。

| コマンド | 内容 |
|---|---|
| `(asdf:test-system :klean)` / `make fixtures` | nano-lean の判定付きフィクスチャ 34 件で、受理・拒否が参照チェッカーと一致するか確かめる |
| `make mutate` | Std の先頭から宣言を 1 つずつ壊し、ちょうどその宣言だけが拒否されるか確かめる |
| `make check-std` | Std 全体を検査する (結果は `out/klean-std.log`) |
| `make profile-std` | sb-sprof で CPU プロファイルを取る (結果は `out/klean-std.sprof.txt`) |
| `make perf-nano-lean` | 比較のため、nano-lean を perf で計測する |

## 使い方

```sh
build/klean [-j N] [--only NAME]... [--limit N] [--skip N] [--verbose] \
            [--profile OUT] [--profile-mode cpu|alloc] FILE.ndjson
```

`-j N` (`--jobs N`) は検査に使うスレッド数で、既定は CPU 数と 8 の小さいほう。`--verbose` と `--profile` は 1 スレッドで検査する。

終了コードの意味は次のとおり。

- 0: 全宣言を受理した
- 1: 拒否した宣言がある
- 2: 使い方の誤り
- 3: 入力そのものが不正

## ソース構成 (`src/`、読み込み順)

| ファイル | 内容 |
|---|---|
| `package.lisp` | パッケージ、`kernel-error`、ハッシュ関数 |
| `name.lisp` | 名前のインターン。組み込み名 (Nat、String、Eq、Quot など) |
| `level.lisp` | 宇宙レベルの正規化と、完全な `≤` 判定 |
| `expr.lisp` | 式のハッシュコンシング (常駐表と宣言ごとの一時表)、代入、抽象化 |
| `env.lisp` | 定数情報 `cinfo` と環境の参照 |
| `ndjson.lisp` | NDJSON の読み込み。正準形の行は専用の照合器 (`fast-line`) で、それ以外の名前・レベル・式の行は割り当てなしのスキャナで、宣言の行は汎用 JSON パーサで読む |
| `tc.lisp` | 型推論、whnf、定義的等価性 (遅延 δ、η、構造体 η、証明無関係性、Nat と文字列リテラル) |
| `inductive.lisp` | 帰納型の検査 (正値性、宇宙、除去先レベル)、recursor の再生成と照合、入れ子帰納型 |
| `check.lisp` | 宣言ごとの検査と商型 |
| `profile.lisp` | sb-sprof による計測 |
| `main.lisp` | コマンドラインの処理 |

## そのほかのディレクトリ

- `tests/`
  - `fixtures.lisp`: ASDF のテストシステム `klean/tests`
  - `mutate.py`: 宣言を壊して拒否されるか確かめるテスト
- `survey/`: nano-lean の調査メモと、Std 検査のプロファイル
- `reference/`: git 管理外。nano-lean のソース、そのフィクスチャ、Std の NDJSON (`reference/nano-lean/.local/std-v4.34.1.ndjson`) を置く
- `build/`、`out/`: 生成物 (git 管理外)

## 現状

- Std v4.34.1: 100,829 定数を検査し、拒否は 0 件。8 スレッドで読み込み約 1.5 秒、検査約 5.5 秒、全体約 7.5 秒。最大メモリ約 4.5 GB。1 スレッドでは検査約 17.5 秒。
- 比較: nano-lean は 1 スレッドで 6.7 秒 (うち読み込み 0.34〜0.39 秒)。
- 並列検査
  - 帰納型と商型は環境を広げるので、主スレッドで順に検査する。それ以外の宣言は環境に加えるだけにして、後でワーカースレッドがまとめて検査する。
  - ワーカーには、ファイル上で自分より前にある宣言だけが見える (`*visible-limit*`)。そのため、検査順を変えても結果は 1 スレッドのときと同じになる。
  - ハッシュコンシングの表、キャッシュ、レベルの表はワーカーごとに持つ。読み込んだ式、名前、環境は共有し、読むだけにする。
  - エラーはファイルの順に報告する。
- GC の設定
  - 検査では約 10 GB を割り当て、ほぼすべてがすぐにごみになる。そのためナーサリーを 512 MB にしている。
  - SBCL は世代 1 以上を回収するたびに空きページを OS に返す (`MADV_DONTNEED`)。返したページに再び触れるとページフォルトが起き、複数スレッドが同時にフォルトするとそれぞれが遅くなる。ランタイムの `small_generation_limit` を上げて、ページを返さないようにしている。
- 読み込みの工夫
  - ファイルは 8 MB ずつ読む。
  - 正準形の行は 1 回の走査で照合する。
  - 複合ノード (適用、束縛子、let、射影) は export の id で既に共有されているので、索引に登録せずに作る。
  - 式の表は各ノードの info 語 (ハッシュ、束縛変数の範囲、フラグ) をノードの隣に持つ。そのため子ノードに触れずに親を作れる。
  - 透過的ヒュージページは使わない。メモリが断片化した環境では直接コンパクションで止まり、読み込みが 1.2 秒から 4.5 秒に延びたため。
- 起動には約 0.24 秒かかる。64 GB のヒープの GC 管理領域に触れるためで、ヒープを 16 GB にすると 0.14 秒になる。
- プロファイル: 検査時間の大半は、代入 (`instantiate-rev`、`instantiate-lparams`) と、それに伴うハッシュコンシング (`mk-app`) に使われている。`mk-app` と `stab-get` の時間は、主に表を引くときのキャッシュミスである。
- 最適化宣言
  - ハッシュコンシングの表とキャッシュを指すスペシャル変数は `sb-ext:always-bound` と型を宣言し、読むたびの未束縛検査と型検査を省く。
  - 表の探索と、式をたどる内側の関数は `(safety 0)` でコンパイルする。
  - ノードの構造体は生成箇所でインライン展開する。
  - Std を 1 スレッドで検査したときの命令数は 13%、サイクル数は 9% 減った。
