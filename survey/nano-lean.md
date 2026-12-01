# nano-lean 実装調査

## 調査対象と読み方

対象は [`sdiehl/nano-lean`](https://github.com/sdiehl/nano-lean) の **v0.4.4、commit `a9f57bb98ef52713ff24a248c50189de0faa8502`**。以下はこのスナップショットの実装の記述であり、Lean カーネル一般の仕様や、すべてのバージョンとの互換性の証明ではない。リンクはこの文書から見たクローン内のソースを指す。性能数値は特記しない限り実測ではなく、実装上の狙い・計算量・README の報告を区別する。

nano-lean は Lean ソースの elaborator ではなく、完成済み宣言を取り込んで型・証明を再検査する Rust 製の独立カーネルである。`nl-fast` が主経路、`nl-ref` が読みやすい参照経路、`nl-mutate` が差分検査、`nl-watch` が Lake プロジェクトの監視ツール。`.olean` は `olean-export` を介して読み、NDJSON またはバイナリ blean も入力できる。手書きの小言語 `.ltc` は別のパーサを持つ。([README](../reference/nano-lean/README.md#L5)、[Cargo.toml](../reference/nano-lean/Cargo.toml#L1)、[nl-fast](../reference/nano-lean/src/bin/nl-fast.rs#L18))

## 全体像とエンジンの境界

```mermaid
flowchart TD
  O[olean / NDJSON / blean] --> I[import: 表構築と依存記録]
  I --> T[primitive / axiom 信頼検査]
  T --> R[宣言の並べ替えと対象選択]
  R --> W[宣言単位の並列 worker]
  W --> S[worker 固有 Session と arena]
  S --> V[value core: NbE 検査]
  S --> C[term core: 項ベース検査]
  V --> C
  C --> N[帰納ブロック・商の検査]
  N --> V
  W --> A[accept cache / 結果]
  L[手書き ltc / export] --> K[unbound 参照 kernel]
```

- 共有 `Store` は取り込み済みの宣言と intern 済み項を保持し、各 worker は独立の可変 arena・計算表を持つ。`nl-fast` の既定は値ベース `Core::Value`、`--term-core` は同じ `Store` に対する項ベース `Core::Term`。`src/kernel/` の `unbound` ベース参照カーネルとは区別する。([checker/mod.rs](../reference/nano-lean/src/checker/mod.rs#L49)、[session.rs](../reference/nano-lean/src/value_checker/session.rs#L79)、[lib.rs](../reference/nano-lean/src/lib.rs#L1))
- 値エンジンは axiom/definition/opaque/theorem を自分で検査する一方、quotient、inductive、constructor、recursor は term エンジンへ橋渡しする。帰納型の生成後に必要な型・規則の検証には値エンジンを再利用する。`--term-core` は単に同じ実装の評価オプションではない。([session.rs](../reference/nano-lean/src/value_checker/session.rs#L123)、[decl.rs](../reference/nano-lean/src/value_checker/decl.rs#L131))
- 各宣言の環境は既存宣言を参照するが、宣言群そのものは先に import 済み。チェック時の可視性は宣言インデックス等で制御する。worker は連続範囲を取得し、近接宣言のキャッシュを温める。並列で「依存先が検査完了するまで待つ」方式ではない。([fast.rs](../reference/nano-lean/src/fast.rs#L198)、[decl.rs](../reference/nano-lean/src/value_checker/decl.rs#L19))
- デフォルトの CLI 設定は worker 1、作業上限 2 億、宣言 arena 上限 4096 MiB、session の保持閾値 64 MiB、fallback 無効。ライブラリの `Limits::default()` は 1 億・256 MiB であり CLI と混同しない。`--fallback` は arena 枯渇時の特定の再検査を許可し、任意の拒否や全ての予算超過を再試行するものではない。([fast.rs](../reference/nano-lean/src/fast.rs#L23)、[checker/mod.rs](../reference/nano-lean/src/checker/mod.rs#L34)、[session.rs](../reference/nano-lean/src/value_checker/session.rs#L30))
- 結果は `Rejected`（不正の判定）、`Declined`（資源不足または未対応）、`Internal`（内部異常）を区別する。通常の宣言拒否は終了コード 1、それ以外の失敗は 2。停止やキャッシュ監査にも別途処理がある。資源不足を「反例が見つかった」と扱わない。([outcome.rs](../reference/nano-lean/src/term/outcome.rs#L24)、[fast.rs](../reference/nano-lean/src/fast.rs#L419))

## 信頼境界と安全に使うための前提

1. Nat/String の組込み簡約は名前を根拠に計算する。import 時の型検査だけでは正しい型を持つ偽の `Nat.add` の本体までは保証しない。攻撃者が本体を差し替えた export は、そのままでは誤った証明を通し得る。`--prelude` で同じ Lean toolchain から作った信頼済み `Init` export と primitive およびその型・本体の依存閉包を照合する。([TRUST.md](../reference/nano-lean/docs/TRUST.md#L1))
2. デフォルトでは公理を制限しない。必要なら `--axioms propext,Classical.choice,Quot.sound` のような明示的許可リストで全宣言を検査する。([TRUST.md](../reference/nano-lean/docs/TRUST.md#L10))
3. `--cache` の accepted 記録は信頼入力である。書込み権限を保護し、`--cache-audit` を使うとヒットも再検査し拒否された記録を検出する。単に hash を用いることは信頼済みの accepted 記録の偽造を防がない。([TRUST.md](../reference/nano-lean/docs/TRUST.md#L16))
4. module view では既定で import の宣言を既知として扱い、自分の宣言のみを検査する。import も検査するなら `--check-imports`。`--declaration` / `--only` / `--limit` も検査範囲を狭める。成功は指定された範囲の成功であり export 全体の検証とは限らない。([nl-fast.rs](../reference/nano-lean/src/bin/nl-fast.rs#L248))

## 再実装の推奨順序

依存関係順に、(1) 名前・レベル・項・宣言と arena/構造共有、(2) 入力の検証と依存収集、(3) universe 比較、(4) 参照型推論と WHNF・定義等価、(5) 帰納型・再帰子・quotient と primitive、(6) 値表現と環境による遅延評価、(7) 文脈付きメモ化と安全な lifetime、(8) 検証スケジューラと accepted cache、(9) 差分・変異・実 export 試験を積み上げる。まず正しい小規模実装を比較対象にし、高速化を一つずつ導入すると、定義等価やメモ化の誤りを切り分けやすい。以下の細部はこの各段階の再現に必要な実装上の契約を示す。

## Std の実測プロファイル

Std の NDJSON を実際に検査した際の入力、ビルド条件、実行コマンド、結果と利用可能だった計測手段は [nano-lean-std-profile.md](nano-lean-std-profile.md) を参照。README に掲載されたベンチマーク値と、この環境の実測を混同しない。

## nano-lean：項・名前・universe level、共有/arena/ID、level 比較、parser・lexer・ファイル形式

### 0. 調査範囲と二つの表現系

対象は `reference/nano-lean` の commit `a9f57bb98ef52713ff24a248c50189de0faa8502`。以下はソースから直接確認できる実装を記す。ライブラリ内部までこの repository に無いものは、推測で補わず「外部クレート側」と明記する。

nano-lean には、同じ Lean 項を表す系が少なくとも二系統ある。

1. **reference kernel / core syntax 用**：`syntax::Expr` と `level::Level`。`unbound::{Name, Bind, Shared}`、所有文字列、`Box` を使う通常の Rust データ構造。共有は `Shared<Expr>`、binder は `Bind<Name<Expr>, Shared<Expr>>` で表す（[syntax.rs#L37-L55](../reference/nano-lean/src/syntax.rs#L37-L55)、[level.rs#L15-L23](../reference/nano-lean/src/level.rs#L15-L23)）。
2. **fast/value checker と高速 import 用**：`term::{Expr, Level, Name}`。全ノードを arena に置き、8 byte の thin/tagged pointer、precomputed hash、hash-consing、declaration index を使う（[expr.rs#L17-L75](../reference/nano-lean/src/term/expr.rs#L17-L75)、[ptr.rs#L9-L47](../reference/nano-lean/src/term/ptr.rs#L9-L47)）。

この違いを保ったまま再現する必要がある。特に、**import 時の式ノードは原則 hash-cons しない**一方、**checker が新規構成する式は hash-cons する**という非対称がある（[importer.rs#L634-L651](../reference/nano-lean/src/import/importer.rs#L634-L651)、[ctx.rs#L121-L124](../reference/nano-lean/src/term/ctx.rs#L121-L124)）。

---

### 1. reference 側の項・level・共有 ID

#### 1.1 `syntax::Expr`

`Expr` は次の 10 種である（[syntax.rs#L40-L53](../reference/nano-lean/src/syntax.rs#L40-L53)）。

- `Nat(Natural)`：`Natural(BigUint)`。`Alpha` / `Subst` 上は BIND 対象を持たない atomic な値で、そのまま clone / equality 比較する（[syntax.rs#L12-L35](../reference/nano-lean/src/syntax.rs#L12-L35)）。
- `Str(String)`
- `Var(Name<Expr>)`：自由変数と bound 変数を `unbound::Name` が区別する。
- `Sort(Level)`
- `Const(String, Vec<Level>)`
- `App(Shared<Expr>, Shared<Expr>)`
- `Proj(String, usize, Shared<Expr>)`
- `Pi(Shared<Expr>, Binder)` / `Lam(Shared<Expr>, Binder)`
- `Let(Shared<Expr>, Shared<Expr>, Binder)`

binder は `Bind<Name<Expr>, Shared<Expr>>` であり、項そのものに binder 名を保持する。bound 変数の de Bruijn 座標、binder の開閉、alpha-equivalence は `unbound` の実装に委ねている。`Expr::pi/lam/let_` は domain/type/value を `Shared::new` し、body も `Shared` にして `bind` する（[syntax.rs#L106-L128](../reference/nano-lean/src/syntax.rs#L106-L128)）。

universe substitution は、identity 代入なら根を clone して返す。そうでなければ `Shared` のアドレス `e.as_ptr() as usize` を key に、**共有子ごとに一度だけ**再帰し、対応する新しい `Shared` を memo する。`Sort` と `Const` の level だけでなく、全ての子、binder body も再帰対象である（[syntax.rs#L57-L104](../reference/nano-lean/src/syntax.rs#L57-L104)）。入力項を借用している間だけアドレスを使い、結果を新規確保する設計であり、ここで pointer key を永続 ID とみなしてはいけない。

#### 1.2 reference kernel の構造 ID cache

reference kernel はさらに、式を `usize` ID に正規化する `kernel::cache::Cache` を持つ（[kernel/cache.rs#L49-L77](../reference/nano-lean/src/kernel/cache.rs#L49-L77)）。

- `nodes: HashMap<Key, usize>` の `Key` は atom は値、binder/App 等は子 ID にした構造 key。ID は `open.len()` を採番し、構造上同じ key には同じ ID を返す（[kernel/cache.rs#L93-L166](../reference/nano-lean/src/kernel/cache.rs#L93-L166)）。
- `pointers: HashMap<usize, (Shared<Expr>, usize)>` は、既に訪れた `Shared` のアドレスから構造 ID を引く。**値に `Shared` の clone を保持する**ので、cache entry の生存中に元ポインタが解放・アドレス再利用されない。entry 数が 262,144 以上なら map 全体を clear し、アドレス再使用による stale ID を防ぐ。構造 key 側の `nodes` は clear しない（[kernel/cache.rs#L79-L91](../reference/nano-lean/src/kernel/cache.rs#L79-L91)）。
- ID ごとに `open`（自由変数を含むか）、`loose`（最大の loose bound depth）、`bound`（bound support bitset）、`wide`（depth 4096 以上を含むか）を子の値から一度だけ合成する。binder body では depth を 1 減らす。`is_closed` は自由変数も loose bound 変数も無い場合である。
- bound support は最初の 64 個を inline `u64`、それ以上を `Box<[u64]>` にする。binder 通過時は各 word を右へ 1 bit ずらし、64 境界の最上位 bit を前の word の最下位 bit に移す。depth 4096 以上では `wide` を立て、`bound_support` は近似 bitset を返さず `None` にする（[kernel/cache.rs#L4-L47](../reference/nano-lean/src/kernel/cache.rs#L4-L47)、[kernel/cache.rs#L169-L177](../reference/nano-lean/src/kernel/cache.rs#L169-L177)）。
- `open_at` の key は `(構造 ID, binder depth, scope)`。scope は local に入るたび新規採番される。level substitution cache は `(構造 ID, BTreeMap を Vec にした (名前, Level) 列)` を key にする（[kernel/cache.rs#L187-L241](../reference/nano-lean/src/kernel/cache.rs#L187-L241)、[kernel.rs#L265-L281](../reference/nano-lean/src/kernel.rs#L265-L281)）。
- `context_key` は、項が実際に参照する bound depth だけを走査し、対応する local の `Name::index()` を集めて小さな ID に intern する。未知の深さを `usize::MAX` で表し、wide かつ loose な項には scope も入れる。よって context 全体ではなく support に依存した cache key になる。一方、`loose` が無い項の `scope` は 0 に正規化する（[kernel/cache.rs#L243-L270](../reference/nano-lean/src/kernel/cache.rs#L243-L270)）。

---

### 2. fast 側：名前、level、項の正確なレイアウト

#### 2.1 名前：`Name` + `NameNode`

名前は木構造で、ダブった prefix まで含めて共有する（[name.rs#L12-L26](../reference/nano-lean/src/term/name.rs#L12-L26)）。

```text
Name::Anon
Name::Str(parent: NamePtr, segment: StringPtr, cached_hash: u64)
Name::Num(parent: NamePtr, number: u64, cached_hash: u64)
```

文字列実体は `StrNode { s: &'a str, hash: u64 }` にあり、名前の segment と `StrLit` で同じ interning を使う。`NameNode` は `kind` のほか、次の interior-mutable cache を持つ（[name.rs#L78-L121](../reference/nano-lean/src/term/name.rs#L78-L121)）。

- `decl: AtomicU32`：初期値 `u32::MAX` は未宣言。宣言追加時に `Store.declars` 上の index を入れ、checker は名前の再 hash・文字列探索ではなくこの index を使う。
- `nat: AtomicU8`：初期値 `u8::MAX`。`Nat.succ/add/sub/.../shiftRight` の 15 種を `NatRed` の discriminant で持つ（[name.rs#L38-L76](../reference/nano-lean/src/term/name.rs#L38-L76)）。
- どちらも `Relaxed` load/store。`PartialEq` はこれらを無視して `kind` だけを比較する。**構築・使用中の公開順序と、cache の論理的初期化を atomic 自体が保証するわけではない**ため、宣言追加・`Names::build`・参照解決の順序が不変条件になる。`reorder` 後は全 declaration index を詰め直す（[reorder.rs#L105-L127](../reference/nano-lean/src/reorder.rs#L105-L127)）。

`Display` は `.` 区切りで再帰表示し、anonymous prefix の直後には余計な dot を置かない。`Dag::lookup(anon, "A.B")` は各 segment を先に `u64` として parse し、成功すれば `Name::Num`、失敗すれば interned 文字列の `Name::Str` を辿る（[name.rs#L125-L142](../reference/nano-lean/src/term/name.rs#L125-L142)、[intern.rs#L236-L247](../reference/nano-lean/src/term/intern.rs#L236-L247)）。

#### 2.2 universe level

fast 側は数値 level を `Nat(n)` では持たず、**`Zero` と `Succ` の鎖**で表す（[term/level.rs#L10-L18](../reference/nano-lean/src/term/level.rs#L10-L18)）。

```text
Zero
Succ(LevelPtr, hash)
Max(LevelPtr, LevelPtr, hash)
IMax(LevelPtr, LevelPtr, hash)
Param(NamePtr, hash)
```

したがって reference 側 `Level::Nat(u32)` と違い、定数も共有 DAG のノードになる。`param` は文字列ではなく interned `NamePtr`。`params_in` は param が許可リストに含まれるかを pointer equality で確認し、`distinct_params` は宇宙引数リストが全て `Param` で、前の要素と重複しないことを確認する（[term/level.rs#L30-L56](../reference/nano-lean/src/term/level.rs#L30-L56)）。

#### 2.3 項 `Expr`

`Expr<'a>` は 11 variant で、compile-time に **32 byte** を assert する（[expr.rs#L17-L83](../reference/nano-lean/src/term/expr.rs#L17-L83)、同ファイルの `size_of` assert）。

| variant | 主要 payload・派生情報 |
|---|---|
| `Var` | `idx: u16`, hash |
| `Sort` | `LevelPtr`, hash |
| `Const` | `NamePtr`, interned `LevelsPtr`, hash |
| `App` | function/argument の `ExprPtr`, hash, `sup: u32` |
| `Lam` / `Pi` | type/body, hash, `sup` |
| `Let` | arena 上の `LetData { ty,val,body,nondep }`, hash, `sup` |
| `Proj` | type `NamePtr`, `idx: u16`, 対象式，hash, `sup` |
| `NatLit` | interned `BigUintPtr`, hash |
| `StrLit` | interned `StringPtr`, hash |
| `Local` | checker 内部用 `id: u32`, type, hash |

`LetData` を `Expr` から外へ出したことで enum の大きさを抑えている。export には存在しない `Local` だけが別にあり、core syntax 上の自由名称とは別の内部識別子である。

各 variant は hash をノードに保持する。`get_hash` は再計算せず field を読む。bound/open 情報も子から構成時に計算する（[expr.rs#L224-L371](../reference/nano-lean/src/term/expr.rs#L224-L371)）。

- `Meta: u16` の bit 15 は `HAS_LOCAL`、下位 15 bit は `nlb`。`nlb` は loose bound 変数の最大 index + 1 に相当する量で、`Var(i)` は `i+1`、閉じたノードは 0。
- App は二本の最大値、Lam/Pi は `max(type.nlb, body.nlb-1)`、Let は `max(ty,val,body-1)`、Proj は子の meta、Local は `HAS_LOCAL` を使う。`saturating_sub` で body に loose 変数が無い場合を 0 にする。
- `sup` は loose bound index 0–31 を bitset で持つ。closed なら 0。対象外の深さを含む場合は `WIDE = u32::MAX` で、正確な小 bitset であることを諦める。binder body の support は 1 bit 右へずらし、type/value と OR する。`nlb > 32` または子が `WIDE` なら `WIDE`（[expr.rs#L185-L221](../reference/nano-lean/src/term/expr.rs#L185-L221)）。
- `mk::local` の hash は tag と `id` から作り、meta は `HAS_LOCAL`。type は `Expr` の構造 equality には残るが、この最適化用 meta/support には加えない。

import では `BVAR_LIMIT = NLB_MASK - 1` で、`u16` へ収まり、かつ **index < 32766** の bvar だけを受け付ける。超過は malformed ではなく `unsupported("bound variable index too large")` となる（[importer.rs#L654-L660](../reference/nano-lean/src/import/importer.rs#L654-L660)）。

#### 2.4 thin/tagged pointer と address invariant

`NamePtr`, `LevelPtr`, `StringPtr`, `BigUintPtr` は `NonZeroU64 + PhantomData<&'a T>` の thin pointer。`as_ref` は保存した address を参照へ戻し、`Deref` も同じである。`PartialEq`/`Hash` は pointee の深い比較ではなく、このハンドル値を使う（[ptr.rs#L9-L47](../reference/nano-lean/src/term/ptr.rs#L9-L47)）。

`ExprPtr` と `LevelsPtr` はさらに上位 16 bit を使う（[ptr.rs#L51-L158](../reference/nano-lean/src/term/ptr.rs#L51-L158)）。

- 下位 48 bit：address（`ADDR = 0x0000_ffff_ffff_ffff`）。
- `ExprPtr` 上位 16 bit：`Meta`。
- `LevelsPtr` 上位 16 bit：slice length。65,535 を超える level list は constructor で panic。
- 対応 arch は x86_64 と aarch64 のみで、他 arch は compile error。構築時に 48 bit を超える address なら黙って切り捨てず panic する。
- lifetime は phantom data と arena への借用で繋ぐ。`as_ref` の unsafe が成立するには、**arena reset より前に全 pointer と全 pointer-keyed cache を破棄する**ことが必要である。

`ExprPtr::same` は、まず pointer equality を試し、次に App/Lam/Pi/Let 等を再帰比較する。ただし `Sort` の level、`Const` の名前と level list は pointer を直接比較し、`StrLit` も pointer 比較、`NatLit` だけ値比較の fallback がある（[expr.rs#L136-L176](../reference/nano-lean/src/term/expr.rs#L136-L176)）。コメントにある「across interning tables」は、**Store の名前・level・文字列・Nat を Ctx が優先再利用する設計とセット**で理解すべきで、独立した二つの Store 間の任意 deep equality ではない。独立 Store の比較には、文字列・数値・level を再帰比較する `import::prelude::Cmp` が別にある（[prelude.rs#L22-L119](../reference/nano-lean/src/import/prelude.rs#L22-L119)）。

---

### 3. hash-consing、arena、import ID、共有の不変条件

#### 3.1 precomputed hash と interning

hash は variant ごとの定数 tag と子の `Hash` から `hash64!` で作る。`MixHasher` は各 word を XOR → wrapping multiply → fold し、最後にも avalanche を掛ける。コードコメントが明示する通り、大きな arena で線形な `FxHasher` が衝突するため、この経路には専用 hasher を使う。byte 列は 8 byte ごとに absorb し、tail は zero padding と byte 長も混ぜる（[term/mod.rs#L15-L83](../reference/nano-lean/src/term/mod.rs#L15-L83)）。

`Interner<'a,T>` は `hashbrown::HashTable<&'a T>`。検索は **precomputed hash + hash が衝突した場合の完全な equality**、追加は `insert_unique`、rehash 時も保存 hash を使う（[intern.rs#L18-L95](../reference/nano-lean/src/term/intern.rs#L18-L95)）。`Dag` は次の 6 表を持つ（[intern.rs#L99-L233](../reference/nano-lean/src/term/intern.rs#L99-L233)）。

```text
names, strings, levels, level_lists, exprs, nats
```

- `find_or_add` は通常 `find_*().unwrap_or_else(add_*)`。`add_*` 単体は uniqueness checked insertion を行う API であり、二重 probe を避ける呼び出し側が既に一意と分かっている場面に使う。
- `find_expr` で返す tagged pointer の meta は、入力の meta を信用せず、保存済みノードと子から `meta_of` で再構成する。
- `let_` はまず stack 上の `LetData` を指す probe を作って検索し、miss のときだけ `LetData` を arena に確保する。これにより、hash 一致の Let のたびに arena を消費せず、stack 上の一時参照を table に残さない（[ctx.rs#L161-L188](../reference/nano-lean/src/term/ctx.rs#L161-L188)）。
- 子 pointer や stored hash は arena address に依存するので、**これらは永続・プロセス間互換の content hash ではない**。永続 cache key は後述の構造 encoder が別に作る。

`Dag::with_capacity(lines)` は `lines/16` で名前・文字列表を事前確保する。Importer は 56 bytes/line で式表の capacity 等も推定する（[intern.rs#L108-L118](../reference/nano-lean/src/term/intern.rs#L108-L118)、[importer.rs#L378-L409](../reference/nano-lean/src/import/importer.rs#L378-L409)）。

#### 3.2 import は DAG を再構成するが式は hash-cons しない

export format は既に `ie` による共有 DAG を与えている。Importer は ID から子 pointer を解決し、`mk::*` で hash/meta/sup を作って **arena.alloc だけ**を行う。`Dag.exprs` は使わない。これは「exported nodes are already shared and checking never looks them up」という明示的な設計である（[importer.rs#L634-L651](../reference/nano-lean/src/import/importer.rs#L634-L651)）。

- 同じ `ie` を複数回参照 → 同じ `ExprPtr` を ID table から返すので共有される。
- 別々の `ie` に同じ構造があっても、import だけでは追加の構造 dedup をしない。
- `mdata` は pointer alias を ID table に入れ、metadata node は作らない。
- name/string/level/level-list/Nat literal は hash-cons する。binder `name` と binderInfo は参照の妥当性確認後、fast 内部項には保持しない（[importer.rs#L676-L706](../reference/nano-lean/src/import/importer.rs#L676-L706)）。

逐次 App の特別 fast path は、expr table が dense で sparse 無し、ID が次の dense index、capacity 内、子が解決済みの場合にだけ、`arena.alloc → dense.push` を小さな loop で繰り返す。hash-cons lookup も一時 Vec 作成もしない（[importer.rs#L411-L470](../reference/nano-lean/src/import/importer.rs#L411-L470)）。

#### 3.3 Ctx の二層 interning

`Ctx<'t,'a>` は長生きする `&'a Store<'a>` と、作業用 `&'t Arena`、作業用 `Dag<'t>` を持つ（[ctx.rs#L11-L37](../reference/nano-lean/src/term/ctx.rs#L11-L37)）。

- name / string / level / level list / Nat は、まず **Store の Dag を探し、あればその pointer を返す**。無いものだけ作業 arena と作業 Dag に intern する（[ctx.rs#L39-L118](../reference/nano-lean/src/term/ctx.rs#L39-L118)）。
- 新規 Expr は作業 Dag だけで hash-cons する。import 済み Store には全式 interner を作らない。
- `max` は `l==r`、左/右 zero を簡約。`imax` は `l==r` や zero、右が `Succ` の場合に `max` へ落とす。詳細は level 比較の節の通り。

これにより「import pointer」と「checker 生成 pointer」が同じ cache で安全に混ざり、hash-cons した生成物同士では pointer equality が使える。Store 自体は作業 arena より長生きしなければならない。

#### 3.4 `Arena` と reset

`Arena` は `bumpalo::Bump` への `Deref` に加え、BigUint 専用の所有列を持つ（[arena.rs#L7-L78](../reference/nano-lean/src/term/arena.rs#L7-L78)）。

- 通常ノードは Bump arena。`BigUint` は `Box<BigUint>` にして `Vec<Box<_>>` が再確保されても中身 address を固定し、その参照を返す。
- `nat_bytes` は `size_of::<BigUint>() + ceil(bits/64)*8` を飽和加算で追跡し、arena 使用量に含める。
- `allocated_bytes` は bump 確保量 + Nat 推定量。`used_bytes` は現在 chunk の未使用末尾を除くため `allocated_bytes - bump.chunk_capacity()`。メモリ計測は未 touch の chunk tail を使わない方針である。
- `reset(&mut self)` は Nat ownership と Nat byte count を消し、次の epoch を採番する。16 MiB を超えた bump は新しい `Bump` にして大きな chunk を残さず、以下なら `Bump::reset` で最大 chunk を再利用する。
- 全 arena/reset をまたいで一意な `epoch: u64` を `AtomicU64::fetch_add(Relaxed)` で採番する（[arena.rs#L20-L72](../reference/nano-lean/src/term/arena.rs#L20-L72)）。

`alloc_nat` の safety comment 通り、返した参照は arena を出られず、reset を跨げない。safe Rust では borrow と `&mut reset` がこれを強制し、unsafe に寿命を伸ばす Session 側では epoch がこれを担保する。

#### 3.5 import ID table：疎な ID に対するメモリ制限

name/level/expr の外部 ID は別 namespace の `u32`。name 0 は `Anon`、level 0 は `Zero` が初期登録済みで、式 ID には reserved 0 は無い。宣言 ID はこれらとは別に、出現順に `declars: Vec` の index を振る（[importer.rs#L378-L409](../reference/nano-lean/src/import/importer.rs#L378-L409)）。

`Table<T>` は `dense: Vec<Option<T>>` + `sparse: FxHashMap<u32,T>` + `holes` を使う（[importer.rs#L282-L375](../reference/nano-lean/src/import/importer.rs#L282-L375)）。

- 通常の連続 ID は `Vec` push の hot path。
- ID 4,000,000,000 のような入力をそのまま巨大 Vec にしない。新規 ID `k` を dense に置いて良いのは、空き slot 数 `holes + max(k-dense.len,0)` が `max(65,536, 現在の dense 充填数)` 以下の場合。
- それ以外を sparse に入れ、二重 ID は dense/sparse の双方を見て `"duplicate index"`。未知・未来参照は `"unknown or forward reference"`。
- 連続した取りこぼしを悪用して dense を際限なく大きくできない設計で、式の連続 App fast path は sparse table が空のときだけ使う。

`max_gap` は形式の制限ではなくメモリ防衛である。疎で out-of-order な ID は条件付きで受け入れられる。

#### 3.6 式変換の memo key と寿命

`Ctx` の式・level cache は全て pointer identity を利用する（[ctx.rs#L11-L22](../reference/nano-lean/src/term/ctx.rs#L11-L22)、[ops.rs#L216-L429](../reference/nano-lean/src/term/ops.rs#L216-L429)）。

- `memo`: `(ExprPtr, operation|arguments) -> (generation,result)`。operation tag は lift=1、instantiate=2、abstract=4 を bit 32 以降に置く。cutoff/depth/amount も key に入る。`fresh` は操作ごとに generation を進め、古い entry は読まない。wrap 時だけ全 clear して 1 に戻す。
- `inst_cache`: **単一かつ closed な代入値**の場合だけ `(対象式, 代入式の pointer bits)` を長寿命 key にする。closed replacement には lifting が不要で、key が全入力を捕捉できるためである。entry が 4,096 に達したら全 clear してから insert する。
- `subst_cache`: `(式, 代入対象 level list, 代入値 level list)`。
- `simp_cache`: level pointer から簡約結果。
- lift で `u16` index を超える場合は `overflow` を立てて結果を cache せず `None` を返す。次の操作のために overflow flag は消す。
- `memocheck` feature では cache hit の結果を再計算と比較する経路があり、「hit があれば無条件で信用」するだけの検証にはなっていない。

value checker の `Session` はこれらを宣言をまたいで保持するため、unsafe に `'static` へ erase した `Ctx`/`Tables` と arena の `epoch` を一緒に保存する。再開時に epoch が同じことを assert し、直前の declaration より後ろを順に処理する場合、かつ local ID が `2^31` 未満の場合だけ再開する（[session.rs#L35-L77](../reference/nano-lean/src/value_checker/session.rs#L35-L77)、[session.rs#L123-L169](../reference/nano-lean/src/value_checker/session.rs#L123-L169)）。`Session` では `state` を `arena` より先に宣言して drop 順も state → arena にする。`arena_mut` は state を破棄して table を完全に空にしてから可変参照を返す（[session.rs#L80-L110](../reference/nano-lean/src/value_checker/session.rs#L80-L110)）。これが pointer interning/cache の核心的な寿命不変条件である。

---

### 4. universe level の簡約・比較アルゴリズム

#### 4.1 fast 側の constructors と normalization

fast 側は二段階ある。

**`Ctx::max/imax` の局所簡約**（[ctx.rs#L82-L103](../reference/nano-lean/src/term/ctx.rs#L82-L103)）：

- `max(l,r)`：`l==r` または `r==0` なら `l`、`l==0` なら `r`、その他は `Max`。交換・結合・支配則の一般正規化はここではしない。
- `imax(l,r)`：`l==r`、`l==0`、`r==0` なら `r`。`r` が `Succ` なら `imax(a,succ b) = max(a,succ b)` により `max(l,r)`。その他は `IMax`。

**`Ctx::simplify` の再帰簡約**（[ops.rs#L13-L68](../reference/nano-lean/src/term/ops.rs#L13-L68)）：

1. `Zero` と `Param` は即返す。それ以外は `simp_cache` を調べ、miss なら `simplify_step` 実行後に保存。
2. `Succ(a)` は `a` を簡約して `succ`。
3. `Max(a,b)` は両辺を簡約して `combine`。`combine` は zero identity に加え、`Succ(a)` と `Succ(b)` なら `succ(combine(a,b))` で succ を外へまとめる。
4. `IMax(a,b)` は両辺を簡約後、`a` が 0 と証明できるか `Succ(p)` かつ `p≤0` の 1 と証明できるなら `b` を返す。そうでなければ `b==0` は 0、`b==Succ` は `combine(a,b)`、それ以外は constructor `imax`。
5. 簡約内の `is_zero(a)` は `try_leq(a,0)` を使うが、`None` は false とみなす。つまり比較不能を「zero」に誤認せず、**簡約されない IMax が残るだけ**にする（[ops.rs#L205-L213](../reference/nano-lean/src/term/ops.rs#L205-L213)）。

level 代入は再帰し、Param は `ks.iter().position` で最初に一致した位置の `vs[i]` に置く。未一致はそのまま。`Max`/`IMax` にはそれぞれ局所 constructor を再適用する。`ks` が空または `ks==vs` なら list substitution は入力をそのまま返す（[ops.rs#L71-L108](../reference/nano-lean/src/term/ops.rs#L71-L108)）。

#### 4.2 fast `try_leq`：差分 counter、Max の両方向規則、IMax の分割

`try_leq(l,r)` は pointer equality を先に true とし、その後両辺を `simplify` して `leq_core(..., diff=0)` を呼ぶ（[ops.rs#L178-L185](../reference/nano-lean/src/term/ops.rs#L178-L185)）。`diff` は外へ外した successor の差で、左 Succ で 1 減らし、右 Succ で 1 増やす。`leq_core` の分岐は、**match の適用順も含めて**次の通り（[ops.rs#L133-L158](../reference/nano-lean/src/term/ops.rs#L133-L158)）。

| 条件（上から順に判定） | 結果・次の動作 |
|---|---|
| 左 `Zero`, `diff>=0` | true |
| 右 `Zero`, `diff<0` | false |
| 両方 `Param` | 同名で `diff>=0` |
| 左 `Param`, 右 `Zero` | false |
| 左 `Zero`, 右 `Param` | `diff>=0` |
| 左 `Succ(a)` | `leq_core(a,r,diff-1)` |
| 右 `Succ(b)` | `leq_core(l,b,diff+1)` |
| 左 `Max(a,b)` | 両方が `r` 以下か（`&&`、短絡） |
| 左が `Param/Zero`, 右 `Max(a,b)` | 少なくとも一方に収まるか（`||`、短絡） |
| 両方 `IMax` で対応する左右が pointer equal, `diff>=0` | true |
| 左 IMax の第二引数が Param | その Param で両辺を分割 |
| 右 IMax の第二引数が Param | 同様に分割 |
| 左 IMax の第二引数が Max/IMax | 分配して再比較 |
| 右 IMax の第二引数が Max/IMax | 同様に分配 |
| その他 | `None`（正規化後も残った想定外形） |

IMax の第二引数 `p` に対する分割は、任意の universe param を **0** と **`succ p`（1 以上の全事案）**に分ける。`l/r` 双方を `p:=0` に代入・簡約して比較し、false なら即 false、true なら同じ `p` を `succ p` に置いた両辺も比較する（[ops.rs#L110-L131](../reference/nano-lean/src/term/ops.rs#L110-L131)）。新鮮な名前を別に作るのではなく、同じ param の後継として表す。

分配関数は第二引数の形に応じて次を作る（[ops.rs#L161-L176](../reference/nano-lean/src/term/ops.rs#L161-L176)）。

```text
imax(a, imax(x,y))  ↦ max(imax(a,y), imax(x,y))
imax(a, max(x,y))   ↦ simplify(max(imax(a,x), imax(a,y)))
```

`try_level_eq` は pointer equality または両方向の `try_leq`。`try_levels_eq` は list pointer equality、長さ不一致の false、各要素の双方向比較。いずれも `None` は `false` と混同せず伝播し、checker では `"universe comparison reached an unexpected form"` の rejection になる（[ops.rs#L187-L204](../reference/nano-lean/src/term/ops.rs#L187-L204)、[checker/mod.rs#L387-L407](../reference/nano-lean/src/checker/mod.rs#L387-L407)）。

#### 4.3 reference `Level::equivalent`：多項式 + 全パラメータ分割

reference 側は順序比較ではなく equivalence 判定を独立実装している（[level.rs#L30-L182](../reference/nano-lean/src/level.rs#L30-L182)）。

まず level を次の形に対応する `Polynomial` へ変換する。

\[
  \max(c,\;u_1+k_1,\;\ldots,\;u_m+k_m)
\]

内部表現は `constant: u32` と `terms: BTreeMap<String,u32>`。`join` は constant と同名 param の offset の各々の max を取り、`canonicalize` は `constant` を全 offset の最大値以上にする。これは param=0 でも `u+k` が `k` になるためで、canonical な比較を可能にする。`succ` は constant と全 offset を checked increment し、overflow は rejection。

`polynomial(cases)` の変換は次の通り（[level.rs#L110-L153](../reference/nano-lean/src/level.rs#L110-L153)）。

- `Nat(n)` は constant `n`、terms なし。
- `Param(u)`：`cases[u]=false` なら 0。true なら `u` を正の場合として constant/offset とも 1 の `u+1`。未割当なら `u+0`（通常の `u`）。
- `Succ` は多項式を succ、`Max` は join。
- `IMax(a,b)` はまず `b` を変換する。`b` が恒等 0 なら 0。`b.constant>0` のように常に正なら `imax=max` で `a.join(b)`。`b` が param 依存で 0 になり得る場合は `None`。

`equivalent(a,b)` の順序：

1. 構造 equality なら true。
2. 両辺が `cases={}` のまま多項式化できたら、その多項式を比較して終了。
3. どちらかが残ったら両辺の全 param を `BTreeSet` に集め、17 個以上なら `Budget::UniverseComparison`。
4. 最大 16 個について各 param を false/true にした **全 \(2^p\) 割当**を試す。true は「その param を新規 param + 1 にした正の場合」を表す。
5. 両辺とも多項式化でき、等しければ次の割当。両方得られて不一致なら false。どちらかが `None` なら `"unresolved universe branch"` の rejection。全割当が一致すれば true（[level.rs#L155-L185](../reference/nano-lean/src/level.rs#L155-L185)）。

つまり乱択ではなく、`imax` の第二引数が 0/正の事案を系統的に展開する。多項式だけで決まる場合には指数的探索を避ける。

#### 4.4 二つの実装と constructor の差

reference constructor は `Nat` を扱えるため、`max(Nat x,Nat y)` は大きい方の Nat、`Nat(0)` は identity。`imax(a,Nat(0))=0`、右が Nat 非 0 または Succ なら max、`a==b` は `a`。代入は未宣言 param に値が無ければエラー（[level.rs#L59-L108](../reference/nano-lean/src/level.rs#L59-L108)）。

fast 側は import 時に生の `Succ/Max/IMax` を構成しておき、Ctx constructor と `simplify` を後から使う。両実装の対応は `checker/tests.rs` で 0,1,u,v と Max/IMax の生成した範囲で相互比較されているが、これは有限の回帰検査であってアルゴリズム自体の数学的完全性証明ではない（[checker/tests.rs#L357-L392](../reference/nano-lean/src/checker/tests.rs#L357-L392)）。

---

### 5. core syntax（`.ltc`）の lexer・layout・parser

#### 5.1 lexer

Logos の `Token` は宣言・query・binder・level の keyword、記号、`Num(String)`, `Str(String)`, `Ident(String)`、layout 用 `VOpen/VClose/VSep` を持つ（[lexer.rs#L6-L113](../reference/nano-lean/src/lexer.rs#L6-L113)）。

- 空白は space/tab/CR/LF/form feed を skip。コメントは `--` から行末まで。
- ASCII identifier は `[a-zA-Z_][a-zA-Z0-9_']*` を dot 区切りで繰り返す。各 segment の先頭は数字不可。
- 数値は `[0-9]+` を String にする。文字列は JSON 互換の escape を含む quote を正規表現で捕らえ、`serde_json::from_str::<String>` で decode。decode 失敗も lexer error にする。
- `fun/λ`、`forall/∀`、`->/→` をそれぞれ同一 token にする。
- 未知字・未完文字列などは `"invalid token at byte {span.start}"` の `Error::Rejected`。位置は文字数ではなく byte offset。
- layout は `offsides::LayoutLexer` に raw token と元 source を渡して構成する。`let` だけを opener、`OpenerRule::Conditional`、対応 bracket は `(` と `)`、tab 幅 4。`parse_expr` は `LayoutMode::Lazy`、program は `Eager`（[lexer.rs#L116-L133](../reference/nano-lean/src/lexer.rs#L116-L133)、[parser.rs#L205-L217](../reference/nano-lean/src/parser.rs#L205-L217)）。
- `offsides` 内部の詳細な indentation 規則は外部クレート側。repository 側で確定しているのは、上記 opener/mode/bracket/tab と、生成 token が grammar の `"v{"`, `"v}"`, `"v;"` に対応することである。

#### 5.2 grammar と優先順位

LALRPOP grammar は `build.rs` の `lalrpop::process_root()` で生成される（[build.rs#L1-L5](../reference/nano-lean/build.rs#L1-L5)）。program は virtual `{}` 内の 1 個以上の command（ただし空 program は別 productionで `Vec::new`）、区切りは物理 `;` または virtual `v;`、末尾区切りも許す（[grammar.lalrpop#L8-L20](../reference/nano-lean/src/grammar.lalrpop#L8-L20)）。

command は `axiom`, `def`, `theorem`, `inductive`, `init_quot`, `infer`, `check`, `eval`, `equal`。signature は `name` または `name.{u,v,...}`（[grammar.lalrpop#L23-L39](../reference/nano-lean/src/grammar.lalrpop#L23-L39)）。

項の文法は（[grammar.lalrpop#L41-L94](../reference/nano-lean/src/grammar.lalrpop#L41-L94)）：

- `fun (x:T) ... => body`、`forall (x:T) ..., body`、単一 `let x:T := v in body`、layout block の複数 let。
- `A -> B` は無名 `Pi` で右結合。application は `App Atom` の左再帰で左結合。binder body は `Expr` 全体なので application より低い優先順位。
- `proj Name i atom` は application 側にあり、後続 atom があればその結果を関数適用の左辺にできる。
- atom：`Prop`=`Sort 0`、`Type`=`Sort 1`、`Sort levelAtom`、名前、levels を伴う名前、`@name[.{levels}]`、Nat、String、括弧。
- level：`succ atom`, `max atom atom`, `imax atom atom`, `atom + small`, atom。`Small` はまず `u32` に parse するため、超過は `"number too large"`。
- `Comma<T>` は 1 個以上しか許さないため、`@f.{}` は文法エラー。空 levels は `@f` または levels なし名前で表す。

#### 5.3 scope resolution の順序

parser は一旦 String 名の `Term` を作り、その後 `Scope` で解決する（[parser.rs#L14-L113](../reference/nano-lean/src/parser.rs#L14-L113)）。

- bare name は `scope.locals` を**後ろから**探索して innermost binder を優先。
- local に無ければ、inductive 構成中だけ `implicit: Option<(inductive名, universe引数列)>` を調べ、同じ名前ならその levels 付き `Const` にする。
- どちらでもなければ level 無し constant。`@name` は local 探索を経ず必ず constant。
- Pi/Lam は domain を現在 scope で解決してから名前を push し、body を解決して pop。Let は type と value の**両方を新しい binder を追加する前**に解決する。したがって同名の let value は外側を指す。
- 複数 binder/let は vector を逆順 fold して入れ子にする。無名 arrow は内部名 `"_"` を使うが、通常の named binder とは scope 上のlookup名を区別する実装である。
- Nat は lexer が数字だけを保証するため `BigUint` parse の expect を使う。自由 `Name` を emitter が受けた場合は rejected となり、emitter は closed declaration のみを export できる。

`offset` は、`Nat(k) + n` を `saturating_add` する。非 Nat で `n > 65536` は `"universe offset too large"`、以内なら `Succ` を n 個重ねる（[parser.rs#L31-L39](../reference/nano-lean/src/parser.rs#L31-L39)）。ここは安全側の布陣ではなく実際の上限・飽和動作なので、そのまま再現が必要である。

#### 5.4 inductive・command 実行と表示の roundtrip

core parser が直接作る inductive block は単一 type である。params を type と各 constructor type の両方に Pi として付け、constructor の `num_fields`・type の `num_indices` は params 以下の Pi 数を数える。初期値は `recursive=false`, `num_nested=0`, `reflexive=Some(false)` で、その後 `Environment::complete_inductive` に渡す（[parser.rs#L142-L202](../reference/nano-lean/src/parser.rs#L142-L202)）。

`run` は parse した command を順に実行し、失敗には 1 始まりの `command N` context を付ける。`session` は command ごとの `Result` を集め、`declarations` は emit 用に各 command の成否を無視して提出済み宣言を集める。失敗した inductive は complete 前の block を提出済みに入れた上でエラーを返す分岐がある（[parser.rs#L252-L326](../reference/nano-lean/src/parser.rs#L252-L326)）。

`Display` は parser に戻せる形を意図し、`Sort 0/1` を `Prop/Type`、constant を `@`、全ての App/binder を括弧付きで出す。binder 名が keyword なら `_` を付けた hint を作り、`NameScope` が自由変数と衝突しない表示名を選ぶ（[syntax.rs#L130-L202](../reference/nano-lean/src/syntax.rs#L130-L202)）。

---

### 6. export の NDJSON 形式と読み取り戦略

#### 6.1 schema と ID 参照

format version は `3.1.0`。fast importer は inductive feature flags を追加した `3.2.0` も受け、reference export checker は `3.1.0` のみを受ける（[schema.rs#L4-L7](../reference/nano-lean/src/schema.rs#L4-L7)、[import/json.rs#L384-L393](../reference/nano-lean/src/import/json.rs#L384-L393)、[export/check.rs#L180-L189](../reference/nano-lean/src/export/check.rs#L180-L189)）。

各 resource の ID key は `in`（Name）、`il`（Level）、`ie`（Expr）。本体 tag は次の通り（[schema.rs#L10-L72](../reference/nano-lean/src/schema.rs#L10-L72)）。

- Name: `str:{pre,str}`, `num:{pre,i}`。
- Level: `param:nameId`, `succ:levelId`, `max:[a,b]`, `imax:[a,b]`。0 は ID 0 の予約 level で、自然数は Succ chain。
- Expr: `bvar`, `sort`, `const:{name,us}`, `app:{fn,arg}`, `lam`, `forallE`, `letE`, `mdata:{expr}`, `proj:{typeName,idx,struct}`, `natVal:"10進文字列"`, `strVal:"文字列"`。
- binder record には `binderInfo`, `name`, `type`, `body`。Let は `nondep` を持つ。
- metadata は最初の行に `{"meta":...}` だけを置き、version を確認する。後続に再び meta は認めない。Name/Level/Expr の entry は ID key と operator key の 2 field、declaration entryは 1 fieldでなければ invalid（[import/json.rs#L14-L37](../reference/nano-lean/src/import/json.rs#L14-L37)）。
- general path は全 ID を `u32`、小さい count を `u16` に制限する。参照先が既に table に無ければ invalid、二重 ID も invalid。疎な ID や既に定義された ID の間での out-of-order は許す（[import/json.rs#L439-L455](../reference/nano-lean/src/import/json.rs#L439-L455)、[importer.rs#L317-L375](../reference/nano-lean/src/import/importer.rs#L317-L375)）。
- `mdata` は alias にする。Nat は decimal string 以外、空、ASCII 数字以外を拒否。fast importer は DoS 対策として 65,536 桁超を unsupported にする（[importer.rs#L272-L278](../reference/nano-lean/src/import/importer.rs#L272-L278)、[importer.rs#L738-L755](../reference/nano-lean/src/import/importer.rs#L738-L755)）。
- declaration は `def/thm/axiom/opaque/quot/inductive`。unsafe/partial definition と unsafe な axiom/opaque/inductive を安全な証明 export としては拒否する。quotient kind `type/ctor/lift/ind` が実際の名前 `Quot/Quot.mk/Quot.lift/Quot.ind` と一致しなければ invalid（[import/json.rs#L144-L199](../reference/nano-lean/src/import/json.rs#L144-L199)）。
- `levelParams` は名前 ID の列であり、全てを `Param` にして重複と非 Param を拒否する。同名の再宣言は `NameNode.decl_idx` の既設定で検出する（[import/json.rs#L202-L244](../reference/nano-lean/src/import/json.rs#L202-L244)）。
- `all` group metadata があれば、自分を含み重複が無いことを確認する。inductive block は types が空でないこと、type/ctor/recursor の配列を読み、全メンバーを連続した `Block { start,types_end,ctors_end,end }` にする。
- 3.2.0 flags は `isImpredicative/isK/hasProjections/hasEta/hasLargeElim` の 5 bit。全て無ければ 3.1.0 由来の `None`、1 つでもあれば残り全ても必須 bool として読む。1 つでも flags 付き inductive があれば `Store.flagged` が立ち、reference kernel が flag を扱えないため fallback を制限する（[term/decl.rs#L20-L50](../reference/nano-lean/src/term/decl.rs#L20-L50)、[import/json.rs#L410-L428](../reference/nano-lean/src/import/json.rs#L410-L428)）。

#### 6.2 `.ltc` → NDJSON emitter の共有不変条件

`emit::Writer` は、構造・ポインタの二種類の dedup を併用する（[emit.rs#L15-L131](../reference/nano-lean/src/emit.rs#L15-L131)）。

- Name は空文字列を ID 0、最後の dot で prefix/末尾に分割し、末尾が `u64` なら numeric segment、それ以外を string segment として再帰出力する。同名文字列は map で再使用。
- Level は `Nat(0)` を ID 0、`Nat(n>0)` を `Nat(n-1)` の Succ record として出す。構造 `Level` を key に dedup。
- `Shared<Expr>` は address → `ie` で dedup するが、さらに完成した JSON record（子は ID）を文字列化したものでも構造 dedup する。
- App 等を訪れる際は子の `Shared` を先に出力するので参照は過去 ID になる。bound variable は `coordinates()` から index を出し、自由変数のみの場合は `"open term"` を拒否。
- quotient primitive は一時的に作った `ty` を record 出力後即 drop するため、**各 primitive の後で pointer ベース `shared` map を必ず clear** して allocator の address 再利用を防ぐ。これは明示コメント付きの重要な不変条件である（[emit.rs#L225-L237](../reference/nano-lean/src/emit.rs#L225-L237)）。
- definition の `regular` hint は、項内で到達する定数の既計算 height と子の最大値 + 1 から作り、宣言名 → height に保存する（[emit.rs#L133-L154](../reference/nano-lean/src/emit.rs#L133-L154)）。
- Let 出力の `nondep` は常に false、binderInfo は常に `default`、inductive の `isReflexive` が `None` なら false にして書き出す。

#### 6.3 reference NDJSON loader と再利用回数による解放

reference loader は `HashMap<usize, Shared<Expr>>` に式を保持し、子 `Shared` を clone する。名前は階層を `Vec<Value>` に保持し、文字列が必要なときは `serde_json::to_string` した配列表現にするため、string segment と numeric segment を区別した一意な表記として使う（[export/check.rs#L33-L113](../reference/nano-lean/src/export/check.rs#L33-L113)）。

file 読みでは optional prepass が expression への参照回数を数える。対象は App、Lam/forall、Let、MData、Proj の構造参照と、declaration の type/value/rule RHS 等。`Sort`・`Const` の level は expression refcount ではない（[export/prepass.rs#L8-L70](../reference/nano-lean/src/export/prepass.rs#L8-L70)）。

- prepass が扱えるのは 3.1.0、既知 record、式 ID が 0,1,2,... と出る形。それ以外では `None` にして通常の全保持 loader に落ちる。未来参照を発見した場合は invalid、refcount overflow は unsupported（[export/prepass.rs#L73-L103](../reference/nano-lean/src/export/prepass.rs#L73-L103)）。
- 第 2 pass では各行処理後にその行が参照した ID の回数を減らし、0 の式を table から削除する。現在の式自身も参照数 0 なら処理後すぐ削除できる。宣言には `owned()` で clone した項を渡すため、後の参照が必要な子だけを共有維持する（[export/check.rs#L420-L451](../reference/nano-lean/src/export/check.rs#L420-L451)）。
- prepass 使用時は式 ID が出現順と一致すること・参照回数の減算が一致することを確認し、終了時に全 count が 0 でなければ drift として拒否する。Stream 入力で prepass が無い場合にも同じ loader が動く。

#### 6.4 fast NDJSON scanner：正準形だけを高速処理し、必ず general parser に戻れる

高速 import は JSON を常に `serde_json::Value` へ変換するのではなく、よくある canonical encoding を byte scanner で `Line` にする（[scan.rs#L5-L57](../reference/nano-lean/src/import/scan.rs#L5-L57)）。

- `fast` は App/forallE/lam を 128 byte window で特別処理し、それ以外と失敗時を `other` で試す。`other` は thm/def/app/bvar/const/forall/lam/let/sort/proj/name/level の特定の field 順・記号列を読み、余白・別の field 順などは `None` にして general `serde_json` に落とす（[scan.rs#L307-L501](../reference/nano-lean/src/import/scan.rs#L307-L501)）。
- 数値は 8 byte lane を使い、先頭 15 桁までをまとめて十進変換し、長い数・境界は checked loop へ。0 以外の leading zero を拒否し、`u32`/`u64` の範囲を確認する。window `id` は最大 10 桁を fold して `u32` にする（[scan.rs#L60-L104](../reference/nano-lean/src/import/scan.rs#L60-L104)、[scan.rs#L129-L157](../reference/nano-lean/src/import/scan.rs#L129-L157)、[scan.rs#L645-L670](../reference/nano-lean/src/import/scan.rs#L645-L670)）。
- name string の fast quoted reader は escape を受理せず general parser へ回す。制御文字は拒否、ASCII のみなら UTF-8 検査を省略し、非 ASCII は UTF-8 検査する。行末は行終端か optional CR + LF だけを許し、空白を黙って早食いしない。
- 128 byte window は利用可能な場合にだけ使う。8 byte load/mask の固定列比較で、binderInfo は default/implicit/instImplicit/strictImplicit を直接処理する。これ以外の binderInfo は general path で読まれる。コメント上、対象の最長 record は 120 byte 未満（[scan.rs#L504-L617](../reference/nano-lean/src/import/scan.rs#L504-L617)）。
- `Batch::scan` は chunk の完全な行だけを処理し、最初と最後の部分行を builder 側の carry に残す。式/universe scratch vector と buffer を前 batch から再利用する（[scan.rs#L215-L268](../reference/nano-lean/src/import/scan.rs#L215-L268)）。
- builder は 16 行先の子 ID の table slot と 8 行先の open child node を prefetch する。aarch64 は `prfm pldl1keep`、x86_64 は `_MM_HINT_T0`。hint は任意 address でも fault/read を起こさない命令として asm で扱う（[importer.rs#L15-L33](../reference/nano-lean/src/import/importer.rs#L15-L33)、[importer.rs#L788-L877](../reference/nano-lean/src/import/importer.rs#L788-L877)）。
- scanner fast path でも構築は `do_app/do_let/...` の同じ検証・hash/meta 計算を通す。canonical でないが valid な JSON は拒否せず general parser が処理する設計である。

大きい file では 4 MiB chunk の positioned read を複数 scanner が並列に行い、builder は chunk 番号順に構築する。8 MiB 超かつ threads>1 で有効になり、read/scan/build および dependency event replay を overlap する（[import/mod.rs#L24-L197](../reference/nano-lean/src/import/mod.rs#L24-L197)）。

---

### 7. blean・olean・accepted cache の形式

#### 7.1 blean binary record

blean の magic・`Record`・`Counts` は外部 `olean_export::blean` から re-export する。magic 一致を sniff して binary、そうでなければ NDJSON とする（[import/blean.rs#L14-L14](../reference/nano-lean/src/import/blean.rs#L14-L14)、[import/mod.rs#L296-L304](../reference/nano-lean/src/import/mod.rs#L296-L304)）。

record tag は以下で固定されている（[import/blean.rs#L17-L38](../reference/nano-lean/src/import/blean.rs#L17-L38)）。

| tag | record | tag | record |
|---:|---|---:|---|
| 0 | Meta | 10 | App |
| 1 | NameStr | 11 | Lam |
| 2 | NameNum | 12 | Pi |
| 3 | Succ | 13 | Let |
| 4 | Max | 14 | Nat |
| 5 | IMax | 15 | Str |
| 6 | Param | 16 | Proj |
| 7 | BVar | 17 | MData |
| 8 | Sort | 18 | Decl |
| 9 | Const | 19 | End |

手動 reader の仕様（[import/blean.rs#L40-L154](../reference/nano-lean/src/import/blean.rs#L40-L154)）：

- integer は 7 bit ずつの LEB128。`u32` は最大 5 byte で最終 byte <= `0x0f`、`u64` は最大 10 byte で最終 byte <= `0x01`。超過・継続しすぎは `bad varint`、不足は `truncated record`。bool は 0/1 だけ。文字列は u32 長 + UTF-8 byte 列。
- 先頭 record は Meta 必須で、後の Meta は拒否。Meta と Decl は `postcard::take_from_bytes::<Record>` で decode してから、一旦 Ndjson record に変換し、`Importer::general` の検証を再利用する。頻度の低い metadata/declaration を別 validator にしない設計である。
- その他の名前・level・expression は payload を直接読み、name/level/expr namespace ごとに出現順の ID を `take_id` で採番する。よって NDJSON のように explicit ID を byte から読むのではない。
- Const は name、universe 数、level ID 列。App は二つの式 ID。Lam/Pi は binderInfo、name/type/body。binderInfo は 0–3 のみ。Let は name/type/value/body/bool。Proj は name/index/struct。各式 record にはさらに 8 byte の info hash、varint、1 byte の情報が続き、fast 表現では読み捨てる。
- End は 12 byte の `Counts` を postcard decodeし、実際に処理した名前・level・式の個数と完全一致すること、そ後に byte が残っていないことを要求する。
- 破損した Counts が巨大な事前確保を引き起こさないよう、予測 record 数は「実 file byte 数」で clamp してから bytes/line 推定に使う。

`Records` は binary byte を介さず `olean_export::Record` を受ける streaming sink でもあり、同じ `do_*` 群と `general` を使う。End が無ければ `"export ended without an end record"`、最初の失敗を保持し、End 後の record を拒否する（[import/blean.rs#L232-L317](../reference/nano-lean/src/import/blean.rs#L232-L317)）。

file 入力では magic 確認後に `memmap2::Mmap` し、Sequential と WillNeed を advise する。読み終えた record を全て消費してから、Impstore 完成前に map を drop して fill 時の peak を下げる。file が map 中に変更・切り詰められないことは unsafe の前提で、truncation は SIGBUS になり得ると明記してある（[import/blean.rs#L367-L377](../reference/nano-lean/src/import/blean.rs#L367-L377)、[import/mod.rs#L35-L48](../reference/nano-lean/src/import/mod.rs#L35-L48)）。

#### 7.2 `.olean` 直接入力

`import::olean` は独自 binary parser を持たず、`olean_export::Env::load` または `load_cone` で roots と import を読み、`blean::Records` sink を通して同じ `Store` を作る。targets 指定時は対象の依存 cone 以外の proof を decode しない（[import/mod.rs#L307-L353](../reference/nano-lean/src/import/mod.rs#L307-L353)）。したがって NDJSON/blean/olean のどの経路でも、内部表現と primitive/forward-reference 検査を共有できる。

#### 7.3 accepted cache は trusted accepted-key ストア

`--cache` は proof や check result の一般的な memo ではなく、過去に受理した宣言の 32 byte content key を記録する。**cache file 自体も trusted input で、key があれば原則その宣言を再検査せず accepted とみなす**（[cache/mod.rs#L1-L8](../reference/nano-lean/src/cache/mod.rs#L1-L8)）。

key の構成（[cache/key.rs#L1-L96](../reference/nano-lean/src/cache/key.rs#L1-L96)、[cache/key.rs#L98-L404](../reference/nano-lean/src/cache/key.rs#L98-L404)）：

- unit は通常 1 宣言、inductive block 全体のどちらか。tag 付き byte 列に name/level/expression/declaration を再帰 encode し、BLAKE3 で 32 byte にする。
- 同 unit 内参照は位置、以前の unit はその unit key + block 内 offset で表すため、直接の body だけでなく参照 closure の content key も含む。後方・未解決の名前を必要とする unit は key を作れず `None`。
- encoder は address ベース stored hash を使わず、名前の文字列/数値、level 構造、Nat の little-endian byte、文字列、宣言付属情報を実値から encode する。Var 以外の式は unit 内で pointer DAG を memo するが、Var は毎回 emit する方が安い。
- cache skip 対象は `Def`, `Thm`, `Opaque`。他の declaration・primitive は environment tag の一部として使う。
- cache の section tag は `NLCACHE1`、crate version + build script の `NL_SOURCE_HASH`、checker core、primitive environment key を BLAKE3 に掛けた値。別 build/core/environment の section は hit させない（[cache/mod.rs#L24-L84](../reference/nano-lean/src/cache/mod.rs#L24-L84)）。
- `NL_SOURCE_HASH` は `src` 全 file、Cargo 設定、build.rs、rustc `-vV`、feature/cfg/profile/target/rustflags 等を含めるため、判定に影響し得る build 変更を無効化対象にする（[build.rs#L7-L57](../reference/nano-lean/build.rs#L7-L57)）。
- file format は外部 `olean_export::accepted`。nano-lean は `checker="nano-lean"` の section を探し、他 checker の section を温存して自 section を置き換える。保存 keys は sort + dedup、lookup は binary search。open 時は mmap し、writer が rename で置換するため map 元 inode が変化しないという前提を使う。
- `cache_audit` のときも hit を見て再検査でき、本来 reject の宣言を誤って記録すれば failure にできる。NDJSON と blean で同じ content key になることを、外部 `olean_export::key::Keys` との比較でも確認する設計である。

---

### 8. 再現時に特に見落としやすい不変条件・未確定範囲

1. **pointer equality が成り立つ範囲を超えない。** fast pointer は arena address、meta、length を含む。Store と Ctx の二層 lookup、hash-consed 子、arena 不変を維持して初めて構造比較・cache key の O(1) 化が成立する。
2. **import expr を不用意に全量 hash-cons しない。** 既に ID DAG なので、そのまま子 pointer を解決して allocate するのが性能設計。逆に Ctx が作る expr は interner を通し、stack probe の LetData を table に残さない。
3. **pointer-keyed cache と reset/address reuse を同時に設計する。** Cache の世代・arena epoch・drop 順、`Shared` owner 保持・clear、永続 hash の分離が一揃いで意味を持つ。
4. **bound metadata は近似層と正確層を区別する。** fast `sup` は 32 を超えれば `WIDE`、reference support は 4096 で `wide`。どちらも未対応を「空 support」としない。
5. **level 比較不能と false を分ける。** fast の `Option<bool>`、simplify 内の保守的 false、checker での rejection、reference の多項式化 `None`/全 param 16 上限を混同しない。
6. **形式レベルの namespace と内部 declaration index は別物。** `in/il/ie` と `u32` sparse table、宣言の連続 index、unit/block index を分けて実装する。
7. **fast scanner は validator の代替ではない。** canonical byte pattern だけを直接処理し、失敗すれば同じ意味の general JSON parser へ落とす。field 順・空白・escape の validity を scanner の性質から推測しない。
8. **`mdata` と binder の表示情報を semantic term に保持しない。** MData は alias、binder name/binderInfo は fast の `Expr` から落ちる。逆に Let の `nondep` は内部に保持する。
9. **Blean の Meta/Decl 詳細と accepted file byte layout は外部定義。** repository 内で確かめられるのは、postcard と `olean_export` の API を介した decode/encode、record tag、varint、End count 検証まで。外部 crate のソースを読まずに metadata schema や accepted section の詳細 byte を推測してはいけない。
10. **`unbound` と `offsides` の内部も外部定義。** 本調査から再現できるのは、これらの型の使い方、name/scope/share の key、layout config と grammar への接続である。ライブラリ自体を再実装する場合は別途そのソースが必要になる。

## nano-lean `value_checker` の値評価・WHNF・インターナー・派生簡約規則

### 0. 調査範囲と読み方

対象は `reference/nano-lean` の実装そのものであり、とくに次を追った。

- `src/value_checker/value.rs`: 値、head、closure、環境、値に付く memo
- `src/value_checker/eval.rs`: syntax → value、β/let、環境 trimming、代入、遅延強制
- `src/value_checker/whnf.rs`: core WHNF、完全 WHNF、δ展開、recursor/projection/quotient/Nat
- `src/value_checker/intern.rs`: 値と neutral の hash-consing
- `src/value_checker/tables.rs`: 全キャッシュ、lossy table、回収・reuse
- `src/value_checker/derive.rs`: hot definition からの分岐付き簡約規則の導出と適用
- `src/value_checker/mod.rs`, `session.rs`: checker の状態、budget、epoch、durable cache
- 直接必要な範囲で `conv.rs`, `infer.rs`, `checker/env.rs`, `checker/nat.rs`, `term/{arena,ptr,expr,decl,outcome}.rs`

以下の出典は `reference/nano-lean/` からの相対パスで示す。本稿は静的なソース調査であり、ソース変更・テスト実行は行っていない。

---

### 1. 全体像: `eval` と WHNF と conversion を分けて考える

この実装は「式を全て正規形へ変換する」器ではない。主な層は次である。

```text
ExprPtr + Env + universe Sub
          │
          ▼ eval.rs
        V<'t>                    β適用・let・即座に分かる projection
          │
          ├──────────────► Lazy domain は必要まで eval しない
          │
          ▼ whnf_core                  recursor / quotient / projection /
          │                            let-bound local head のみ
          ▼ whnf                       core + Nat native reduction + δ展開
          │
          ▼ conv.rs                    値同士を直接 def_eq
                                    （readback / quote は使わない）
```

重要なのは、**`eval` が返す値は一般には WHNF ではない**ことである。例えば、定数が head の recursor 適用は `eval` では neutral の spine を作るだけで、recursor 簡約は `whnf_core` 以降が担う。一方、λへの適用は `eval`/`apply` の時点で β簡約する。

出典: `src/value_checker/eval.rs:87-167`, `eval.rs:279-314`, `eval.rs:591-629`, `whnf.rs:31-75`, `whnf.rs:77-129`。

#### 1.1 値の「詰まり」を表す専用の `Stuck` はない

詰まった項は `K::Neu(head, args)` のまま残る。簡約関数の多くは `R<Option<V>>` を返し、

- `Ok(Some(r))`: 一段以上進める結果 `r` ができた
- `Ok(None)`: 現時点では簡約できない。呼び出し側は元の neutral を保持する
- `Err(Stop)`: 型検査上の reject、内部失敗、または budget/stack/arena 枯渇

という三状態を取る。`Stop` はセマンティックな「non-equal」や「stuck」ではなく、`R` チェーンを抜ける制御である。通常のトップレベルでは `Vc.fail` に `Failure::{Rejected,Declined,Internal}` が記録される（`src/term/outcome.rs:1-52`, `src/value_checker/mod.rs:199-221`）。

---

### 2. 値表現 `Val`, `K`, `Head`

出典: `src/value_checker/value.rs:7-74`。

#### 2.1 `V<'t>` は arena 内の共有ポインタ

```rust,ignore
type V<'t> = &'t Val<'t>;

struct Val<'t> {
    k: K<'t>,
    open: bool,
    memo: Cell<Option<&'t Memo<'t>>>,
}
```

値そのものは immutable だが、memo だけ `Cell` で後付けする。`key(v)` は `Val` の address、`addr(v)` は同じ address の `NonZeroUsize` である。後者は niche を使い、環境 push のキャッシュ entry を小さくする（`value.rs:254-264`, `tables.rs:132-134`, `tables.rs:490`）。

#### 2.2 `K`: 値の外形

| variant | 中身 | 意味・評価上の扱い |
|---|---|---|
| `Sort(LevelPtr)` | universe level | これ以上 WHNF しない |
| `Pi(V, Clo)` | 評価済み domain、codomain closure | codomain は引数を与えて `inst` する |
| `Lam(&Lazy, Clo)` | 遅延 domain、body closure | domain は型が必要な時だけ `force` |
| `Neu(Head, &[V])` | head と application spine | stuck な適用、定数、projection、local をすべて表す |
| `Nat(&BigUint)` | 任意精度自然数 | native literal 表現。必要時に `Nat.zero`/`Nat.succ` へ変換 |
| `Str(&str)` | 文字列 | 必要時に `String.ofList`/`List`/`Char.ofNat` へ展開 |

`Neu` は「自由変数だけ」の neutral ではない。未展開の定数、未知の公理、recursor の major が constructor と判明しないもの、projection、local などを一本化している。

#### 2.3 `Head`

```rust,ignore
enum Head<'t> {
    Local(u32, V<'t>, Option<V<'t>>),
    Const(NamePtr<'t>, LevelsPtr<'t>),
    Proj(NamePtr<'t>, u16, V<'t>),
}
```

- `Local(id, ty, None)`: 通常の rigid local。ID は `Vc.next_local` で単調増加し、同一 checker 内で再利用しない。
- `Local(id, ty, Some(x))`: let 相当の local。head として現れた時だけ `x` に展開する。spine `args` があれば `x args` にして core WHNF を続ける。
- `Const(n, ls)`: 定数名と universe instance。body は値に入れず、宣言表を引いて必要時に δ展開する。
- `Proj(name, field, s)`: `s.field` の stuck projection。`name` は構造体名、`field` は field index。

local は専用の `local()` で直接 arena に作られ、intern しない。ID が一意なので intern しても必ず miss するためである（`value.rs:56-63`, `mod.rs:301-314`, `intern.rs:22-35`）。

#### 2.4 `open` の不変条件

`Val.open` のコメント上の意味は **「local を含みうる。closure 環境を通して over-approximate する」**である（`value.rs:9-13`）。

したがって、少なくとも次の読みが必要である。

- `open == false`: local が無いことが保証されるので、local 代入や環境依存の最適化で安全に shortcut できる。
- `open == true`: local があるとは限らない。保守的に余計な探索や制限をしてもよい。
- `fresh_local` は常に `open = true`。
- neutral は `head` と spine の全引数から計算する。`Local` は true、`Const` は false、`Proj` は struct の `open` を継承し、さらに全引数を OR する（`intern.rs:175-199`）。
- `Pi` は通常 `domain.open || closure.env.open`、`Lam` は closure 環境の `open` で構成する（`eval.rs:205-234`）。

この bit が correctness と最適化の両方に効く。`subst` は `!open` をそのまま返し、hot rule の template 計量も closed 部分を歩かない。derivation 中の型依存 η/K 展開や、opaque Nat の扱いも `open` で制御される。

---

### 3. universe 代入 `Sub` と closure

#### 3.1 `Sub` は正規化された universe-level 代入

```rust,ignore
struct Sub<'t> {
    ks: LevelsPtr<'t>,  // 宣言の仮パラメータ列
    vs: LevelsPtr<'t>,  // 実パラメータ列
}
```

`Vc::sub(ks, vs)` は `ks` が空、または `ks == vs` なら checker 共通の identity `self.id` を返す。これにより identity の表現が一意になり、値・eval cache の key が揺れない（`value.rs:81-91`, `mod.rs:293-299`）。

- `Sort` は `subst_level` で level 内を置換する。
- `Const` は `Ctx::subst_levels` で level 列を置換する。
- `eval_at(ks, ls, e)` は `Sub` を作り、`Env::EMPTY` で `eval` する。
- identity の application head が `Const` なら、一度 `V` を作らず `Head::Const` を直接 spine 構築へ渡す fast path がある（`eval.rs:179-193`, `eval.rs:279-298`, `eval.rs:883-900`）。

transformer ではなく、**式の free de Bruijn variables は `Env`、universe parameters は `Sub`**、という二本立てである。

#### 3.2 `Clo` と `typed`

```rust,ignore
struct Clo<'t> {
    env: Env<'t>,
    sub: Sub<'t>,
    body: ExprPtr<'t>,
    typed: bool,
}
```

`typed` は単なる型注釈の有無ではなく、body の評価方法を変える。

```text
Clo.typed = false → inst = eval(env + x, sub, body)        // 項の値
Clo.typed = true  → inst = infer(env + x, sub, body, Only) // body の型
```

通常の `Lam`/`Pi` の body closure は false。`type_of(Lam(domain, c))` は domain を `force` し、`Clo { typed: true, ..c }` を持つ `Pi` を作る。すると Pi の codomain から lambda body の「値」ではなく「型」が得られる（`eval.rs:569-578`, `infer.rs:62-68`）。

これを一律 `eval` に変えると型推論が壊れるため、再実装時の重要な不変条件である。

#### 3.3 `Lazy`

```rust,ignore
struct Lazy<'t> {
    env: Env<'t>,
    sub: Sub<'t>,
    e: ExprPtr<'t>,
    val: Cell<Option<V<'t>>>,
}
```

lambda の domain は `eval` で遅延化される。`lazy()` は `(env.key, sub, e)` で intern し、open/closed 別 table に入れる（`eval.rs:197-213`, `eval.rs:316-334`）。

```rust,ignore
force(l):
    if l.val != None:
        return cached
    v = eval(l.env, l.sub, l.e)
    l.val = Some(v)
    return v
```

出典: `eval.rs:560-567`。

---

### 4. 環境: 1 word の `Env`、node run、frame

出典: `src/value_checker/value.rs:93-249`, `eval.rs:32-85`。

#### 4.1 データ構造

```rust,ignore
struct Env<'t>(Option<&'t EnvObj<'t>>);  // Option niche で 1 pointer

enum EnvObj<'t> {
    Node(EnvNode<'t>),
    Frame(Frame<'t>),
}

struct EnvNode<'t> {
    head: V<'t>,       // この node が表す最新の binding
    tail: Env<'t>,     // 一つ古い binding 側
    base: Env<'t>,     // node run の下の frame（または Nil）
    depth: u32,        // この node を含む連続 node 数
    open: bool,
}

struct Frame<'t> {
    vals: &'t [V<'t>],
    open: bool,
}
```

`EnvObj` は 32 bytes であることを compile-time assert している。index 0 が最新 binding であり、de Bruijn index と一致する。

`Node` で `i < depth` なら `i` 個下の node の `head`、そうでなければ `base.vals[i - depth]` を読む。`base` が frame なので、run を越える検索を毎回先頭から辿る必要はない。node walk は 2 links ずつ unroll するが、unsafe の根拠は `i < depth` である（`value.rs:108-158`, `value.rs:183-207`）。

概念的には次である。

```text
Env.Node v0 → v1 → v2 → base Frame [v3, v4, ...]
             depth = 3

get(0) = v0, get(1) = v1, get(2) = v2,
get(i) = base[i - 3]  (i ≥ 3)
```

#### 4.2 push は共有し、深い run は frame へ畳む

```text
push(env, v):
    open = v.open || env.open
    key  = (addr(v), env.key)
    envs[open] を lookup し、hit なら同じ Env を返す

    miss:
      env が Node(n) なら base=n.base, depth=n.depth
      それ以外なら base=env, depth=0
      depth < RUN(64) なら depth+1 の Node を作る
      depth == 64 でさらに push するなら collapse
```

`collapse` は `v` と `env.iter()` を 1 個の `Vec` に集め、canonical frame を作る。これで lookup は最悪でも 64 links 以内に抑え、長い β-chain を node の深い連結リストのままにしない（`eval.rs:23-29`, `eval.rs:32-85`）。

`env.iter()` は node の `tail` を順に読み、frame に達したら slice 順に読むので、latest-first の全 binding を列挙する。collapse が index 順を逆転させてはいけない。

#### 4.3 環境の interning と identity

- node push は `Lossy<(NonZeroUsize, usize), Env, 16>`。key は `(value address, 元 Env address)`、open/closed 別。
- frame は `Logged<&Ptrs, Env>` に入れる。`Ptrs` は `[V]` の transparent wrapper で、hash/equality は **pointer identity と長さ**。
- 同じ frame 内容なら `EnvObj::Frame` と values slice を共有する。
- lossy table から node run の entry が evict されれば、同じ論理内容の node run を別 address で再構築しうる。これは cache miss を増やすだけで、環境の意味は変えない。

出典: `intern.rs:65-89`, `eval.rs:531-548`, `tables.rs:130-140`。

#### 4.4 support trimming: closure が必要な slot だけ取る

lambda/Pi を closure にする直前に `trim(env, e)` を行う。未使用 capture を残すと、「実際には同じ closure」が別々の `env.key` になり、値 interning と eval memo が効かなくなるためである（`eval.rs:197-234`, `eval.rs:463-529`）。

##### support の表現

- 32 slots 以内の近似ではなく exact mask `u32`。
- `WIDE == u32::MAX` の場合だけ、昇順・重複なしの `&[u16]` を遅延構築。
- wide support は cache `support: ExprPtr -> Option<&[u16]>`。
- exact に保持する上限は 256 slots。超えた場合や stack guard に掛かった場合は `None`。
- `Lam`/`Pi` では body の index 0 を binder として落とし、その他を 1 ずつ下げて domain と union する。`Let` は type/value と、body の支持を同様にずらして union する。

出典: `eval.rs:632-693`, `eval.rs:757-816`, `src/term/expr.rs:184-240`。

##### `trim` の分岐順

```text
s = slots(e)
  None             → 元 env を保持（正確な支持が大きすぎる）
  empty support    → Env::EMPTY
  dense [0..max] かつ env.size=max+1 かつ env.depth≤8
                    → 元 env をそのまま再利用

  wide かつ max+1≥128 かつ max+1 > 4×使用slot数
                    → 元 env を保持
                      （dummy を詰めた巨大 dense frame の方が高い）

  32-bit mask なら (env.key, mask) の prunes cache を先に引く

  buffer[0..=max] を dummy で初期化
  env と support を lockstep に走査し、使用中の値だけ buffer[j] に入れる
  足りない binding があれば Rejected("unexpected bound variable")
  frame_in(buffer, copied_values.open) で intern して返す
```

dummy は `Sort 0` の closed value である。読まれない slot だけに入れ、de Bruijn index を詰め替えずに維持する。wide な pruning は 2 次式になりうるため exact support を諦める設計である（`eval.rs:580-589`, `eval.rs:463-529`, `mod.rs:121-161`）。

#### 4.5 environment projection cache は support 一致を別途確認する

open application の普通の eval cache key は `(e, sub, env.key)` だが、それだけでは別環境への再利用が効かない。そこで `eval_proj` は `(e, sub) -> (以前の Env, 結果)` を持ち、現在の env と以前の env が **式の実際の support 上で pointer-equal** なら結果を再利用する（`eval.rs:153-167`, `eval.rs:250-301`, `eval.rs:269-277`）。

`agree` と `seek` は node run と frame を両環境で一度ずつ走査する。共通 suffix の address が同じなら残りの比較を省略する。hit した結果は現在の exact env key にも `eval_memo` へ挿入するため、次回は support walk が要らない（`eval.rs:719-754`）。

---

### 5. arena と値インターナー

#### 5.1 arena の寿命

`Val`, `EnvObj`, `Lazy`, spine slice, frame slice などは `bumpalo::Bump` 相当の `Arena` に置く。途中解放はせず、reset 時に一括解放する（`src/term/arena.rs:11-79`, `src/value_checker/mod.rs:121-161`）。

`BigUint` だけは安定 address のため `Vec<Box<BigUint>>` に所有を置き、参照を `Val` に持たせる。Vec が再配置しても Box の中身は動かない。reset で Vec を clear する。`nat_bytes` も arena 使用量に加算する（`term/arena.rs:14-37`）。

reset は以下を行う。

- arena `epoch` を global `AtomicU64` から新しい値へ進める
- BigUint を全て解放
- 16 MiB を超える大きな arena なら Bump ごと作り直す
- それ以下なら最大 chunk を残して `Bump::reset`

Session は arena を reset しても古くなった参照を使わないことを、この `epoch` で assert する。値 memo epoch、lossy table epoch、arena epoch は別物なので混同しない（`arena.rs:47-78`, `session.rs:35-88`）。

#### 5.2 syntax pointer も hash-cons 済み

`ExprPtr` は arena address の下位 48 bits と、上位 16 bits の metadata を 1 word に詰める。metadata の `nlb` を使い `closed()` を即判定する。`LevelsPtr` は address と slice length を同様に 1 word へ詰める（`src/term/ptr.rs:38-121`）。

そのため value cache の key は構造体の deep equality を必要とせず、`ExprPtr`, `LevelPtr`, `LevelsPtr`, `NamePtr` の equality/hash を使う。

#### 5.3 `HKey` と `mk`

出典: `src/value_checker/intern.rs:11-154`。

| value | interning key |
|---|---|
| `Sort(l)` | `l` |
| `Pi(d,c)` | `key(d), (c.env.key, c.sub, c.body, c.typed)` |
| `Lam(l,c)` | `l` の address、同じ closure key |
| `Const(n,ls)` | `n, ls` |
| `Proj(n,i,x)` | `n, i, key(x)` |
| `Str(s)` | `s.as_ptr(), s.len()` |
| `Nat(n)` | `HKey` ではなく BigUint の値/hash |
| `Local` | intern しない（`hkey` では `unreachable!`） |

`mk` は open/closed を table index に含め、hash miss 時だけ `Val` を確保する。repopulation 後の比較は保存済み `v.k` から `hkey` を再計算し、table には key の複製を置かない。

ただし次の例外を再現に入れないと高速性が変わる。

1. **通常の `mk(K::Pi)` は probe せず毎回確保する。** Pi は再発が少なく、probe の方が高いという判断。
2. **派生規則の代入が作る Pi だけ `mk_pi` で intern する。** 同じ rule fire が Pi を繰り返し作るためで、recursor chain でも共有を保つ狙いがある。
3. `mk(K::Nat(n))` は `nat(n.clone())` に委譲し、内容 hash-cons する。
4. `mk(K::Neu)` は spine なし専用（debug assert）。spine 構築は `neu` を使う。

#### 5.4 neutral spine の構築

```text
neu(h, sp, rest):
    n = len(sp) + len(rest)
    hash = hash(h, n, addresses(sp ++ rest))

    neus を hash で探し、次を全部確認:
      保存 hash が同じ
      spine 長が同じ
      head_eq(h, saved_head)
      sp/rest の各要素が pointer-equal

    hit → saved value
    miss → open を再計算し、sp++rest を arena slice に一度だけ格納
           Val と (hash,V) を作って insert
```

連結時に `sp` が空なら余分な一時配列を作らず `rest` を直接 copy し、非空なら arena の `alloc_slice_fill_with` で最終 slice を一度だけ埋める（`intern.rs:47-63`, `intern.rs:157-200`）。

`head_eq` は local ID、constant の名前と levels、projection の名前・index・struct pointerを比較する。local の型/let 値は ID 一意性の下で key に入れない。

`neus` は open/closed を分けず、open は key から決まる neutral の一 table。一方、spine なし `mk` は `hc[open]` を使うため、**全ての neutral が全経路を通じて一個の table に入ると仮定してはいけない**。pointer equality は高速な肯定判定であり、論理的等価性の完全判定ではない。

#### 5.5 Nat/string の interning

- Nat は `nat::hash(n)` で探索し、同じ BigUint なら既存値を返す。hash と値を `(u64,V)` として保存し、rehash で BigUint を読み直さない。
- 1 limb 以下は軽い hash、巨大 Nat は 8 lane の wide hash を使う（`whnf.rs:428-447`, `checker/nat.rs:107-172`）。
- Str の intern key は **内容ではなく pointer + length**。文字列表現そのものは store の immutable string に依存し、conversion 側の structural same は文字列内容も比較する（`intern.rs:22-35`, `conv.rs:108-115`）。

---

### 6. `eval.rs`: syntax から値への評価

#### 6.1 評価 cache と基本手順

出典: `src/value_checker/eval.rs:87-267`。

```text
eval(env, sub, e):
  e が Var(idx) なら cache/tick を通さず env.get(idx)
    見つからない → Rejected("unexpected bound variable")

  closed = e.closed()
  closed なら env を Env::EMPTY に置き換える

  key/hash:
    closed → eval_closed[(e,sub)]
    open   → eval_memo[(e,sub,env.key)]

  hit → 即 return

  eval_miss:
    stack guard → tick
    必要なら開いた application 用 eval_proj を試す
    構文で分岐して v を構築
    成功時のみ cache へ挿入
    return v
```

- closed cache は完全な `Memo`、open exact cache は最大 `2^16` slots の lossy direct-mapped table。
- eval の失敗は成功値を入れない。
- cache hit 自体には `tick` がない。miss では stack guard の後に work tick を消費する。
- memocheck の再計算中は audited lookup で cache 読み書きを迂回路線にし、hit と再計算を照合する（`memocheck.rs:9-38`）。

#### 6.2 各 `Expr` の分岐

| syntax | 動作 |
|---|---|
| `Var` | env lookup。loose bound variable が環境に無ければ reject |
| `Sort` | universe substitution して `K::Sort` |
| `Const` | levels を substitute し、spine なし `Head::Const` |
| `App` | application spine を flatten し、head/args を評価して `apply` または `neu` |
| `Lam` | env を trim、domain は `Lazy`、body closure は `typed=false` |
| `Pi` | env を trim、domain は即 `eval`、body closure は `typed=false` |
| `Let` | value を eval して env push、body を eval。`Local` 値を介さず直接 zeta 相当 |
| `Proj` | struct を eval し、constructor application なら即 field、そうでなければ `Head::Proj` |
| `NatLit` | BigUint を値として intern |
| `StrLit` | immutable `str` slice を持つ値 |
| `Local` | syntax からの評価は reject。値の local は binder/derivation が作る |

出典: `eval.rs:168-244`, `eval.rs:550-558`。

#### 6.3 application spine の順序と最適化

16 引数までは heap を使わない。

```text
f = 元の application
args_expr = [uninit; 16]
f が App の間:
  ちょうど16個を超えるなら eval_app_wide(元の式全体) へ
  args_expr[n] = arg; n++; f = fun

head = eval_head(env,sub,f)
args_expr を reverse 順（元の左から右へ）に eval
eval_spine(head, values)
```

16 個より多い場合は `SmallVec<[ExprPtr;32]>` と `SmallVec<[V;32]>` に切り替え、application を最初から flatten し直す。評価済み引数だけを使い、head は `Const + identity Sub` なら `Head` のまま渡す（`eval.rs:168-193`, `eval.rs:279-314`）。

#### 6.4 `apply`: β-chain と neutral spine

出典: `eval.rs:591-629`。

```text
apply(f, args):
  i = 0
  while i < args.len:
    f.k によって:
      untyped Lam(c):
        env = push(c.env,args[i]); body=c.body; i++
        さらに次の実引数があり、body が syntax 上 Lam の間:
          env = push(env,args[i]); body=そのbody; i++
        f = eval(env,c.sub,body)   // 入れ子 λごとに中間値を作らない

      typed Lam(c):
        f = inst(c,args[i]); i++    // 実際には body 型を作る経路

      Neu(h,sp):
        return neu(h,sp,args[i..])  // 残りをまとめて連結して終了

      それ以外:
        Rejected("expected a function")
  return f
```

`typed=true` の Lam は `type_of(Lam)` が作る Pi に似た型 closure であり、通常の term lambda 適用とは分けて理解する必要がある。

#### 6.5 projection の軽い即時簡約

`eval(Proj)` で呼ぶ `proj` は、struct が既に `Neu(Const ctor, args)` で、その head が `Declar::Ctor` なら、`args[num_params + field]` を即返す。 unfold や recursor は使わない。そうでなければ `Head::Proj` の neutral を作る（`eval.rs:550-558`）。

これと `whnf.rs::reduce_proj` の違いは、後者が struct を **完全 `whnf`** して constructor を露出し、String も constructor 形へ変換する点である。

---

### 7. local 代入 `zeta`/`subst`: 値グラフを壊さず共有を保つ

出典: `src/value_checker/eval.rs:337-461`。

`zeta(x,v,t)` は local head `x` の ID を `v` に置き換える。一般の `subst(bindings,t)` も同じ実装を使う。各呼び出しに `FxHashMap<value address, result>` を作り、同じ open DAG node を一度しか歩かない。

```text
zeta_val(t):
  if !t.open: return t
  if memo[t] exists: return it
  guard; tick

  Neu(head,args):
    args' = args を再帰代入
    head' =
      Local(id) で bindings にある → replacement value を関数とみなす
      Proj(n,i,s) → s を代入し、変わっていれば proj(n,i,s')
                    （変わらなければ元 head）
      その他 → 元 head

    head が元のまま かつ args が全て元 pointer → 元 t
    head が Neu のまま                     → neu(head',args')
    replacement/proj 結果になった         → apply(result,args')

  Pi(d,c):
    d' = zeta(d)
    env' = zeta_env(c.env)
    両方同じなら元 t、そうでなければ mk_pi(d', Clo{env:env',..c})

  Lam(l,c):
    l.env と c.env を別々に zeta_env
    両方同じなら元 t
    変われば domain Lazy と body Clo を再 intern/再構築
    （domain は force しない）

  Sort/Nat/Str:
    元 t

  memo[t] = result
```

環境代入も `!env.open()` なら即 return。Node は tail/head を再帰し、変化が無ければ元の env を返す。Frame は全要素を代入し、変化があれば canonical frame にする（`eval.rs:427-461`）。

重要な最適化不変条件は、**代入結果が論理的に同じなだけでなく、変更のない subgraph は元 pointer のまま返す**ことである。以後の pointer-keyed cache と sharing がこれに依存する。

---

### 8. `force`・`whnf_core`・`whnf`・`quote` の違い

これは本実装で最も混同しやすい部分である。

| 操作 | 入力 | すること | しないこと | memo |
|---|---|---|---|---|
| `eval` | `ExprPtr`, `Env`, `Sub` | syntax を値にし、β・let・即時 projection は実行 | 定数 δ、一般的な recursor、native Nat の繰り返し WHNF | `(expr,sub[,env])` tables |
| `force` | `&Lazy` | 保存した env/sub で lazy 式を `eval` | 結果をさらに WHNF しない | `Lazy.val` |
| `whnf_core` | `V` | root の recursor/quotient/projection/let-local を一段以上簡約 | root の δ展開、root の native Nat | `Val.memo.whnf_core` |
| `whnf` | `V` | `whnf_core → reduce_nat → δ` を繰り返す | lambda/Pi の body の再帰正規化、一般的な全引数の正規化 | `Val.memo.whnf` を途中経路にも |
| `quote` | **存在しない** | ― | ― | ― |

出典: `eval.rs:87-267`, `eval.rs:560-567`, `whnf.rs:31-129`。

#### 8.1 `quote` がないことの明確化

`src/value_checker` には値を `Expr` へ readback する `quote`/`reify` 関数はない。`whnf.rs` にある `reduce_quot`、`quot_major` は **quotient type の eliminator** の処理であり、NbE の quote ではない（`whnf.rs:245-273`）。

等価性は closure を fresh local で開きながら値同士を比較し、lambda の domain だけ必要なら `force` する。従って、再実装時に「βη long normal form を quote してから構文比較」に置き換えるのは別設計である（`conv.rs:41-85`, `conv.rs:205-243`）。

また、`whnf` は weak head であり、lambda body、Pi codomain、spine の全引数まで正規化する full normalization でもない。

---

### 9. WHNF の正確な手順

#### 9.1 `whnf_core`

出典: `src/value_checker/whnf.rs:31-75`。

```text
whnf_core(v):
  v が Neu でない            → v
  head が Local(...,None)   → v
  memo.whnf_core があれば   → cached

  tick; stack guard
  head ごとに:
    Const(n,ls):
      reduce_rec(n,ls,args)
        Some(r) → whnf_core(r)
        None    → 元 v

    Proj(_,idx,s):
      reduce_proj(idx,s)
        Some(field) → f = apply(field,args); whnf_core(f)
        None        → 元 v

    Local(...,Some(x)):
      f = apply(x,args)
      whnf_core(f)

  memo.whnf_core = result
```

root では δ/native Nat を呼ばないが、`reduce_rec` と `reduce_proj` は major/struct に **完全 `whnf`** を使う。したがって「core は呼び出し木全体で δを絶対に使わない」ではなく、「**今見ている root の head を勝手に δ展開しない**」が正しい。

#### 9.2 `whnf`

出典: `src/value_checker/whnf.rs:77-129`。

```text
whnf(v):
  rigid local None, Sort, Pi, Lam, Nat, Str → 即 v
  memo.whnf hit → 即 return
  stack guard

  t = v; path = []
  loop:
    tick
    memo.whnf(t) があれば r=それで break

    path.push(t)
    t1 = whnf_core(t)

    reduce_nat(t1) が Some(n) なら r=n で break

    deriving かつ opaque_nat(t1) なら t1 を即 return
      ※ この早期 return では path を書き戻さない

    unfold(t1, rules=true) が:
      Some(next) → t=next して続行
      None       → r=t1 で break

  path の全値 p について memo(p).whnf=r
  return r
```

`whnf_core` の結果を再び `whnf_core` で潰し、native literal と δを交互に進める。let 値や recursor の結果が別の定数 head になっても、loop が続くので最終的に head normal か stuck neutral に到達する。step budget が無限 δ循環を止める。

#### 9.3 derivation 中の opaque Nat

`opaque_nat(v)` は `v.open && Neu(Const(n,_),_) && n.nat_red().is_some()`。derivation 中だけ、native literal reduction ができなかった open Nat 呼び出しを δ展開せずに止める。コメント上の狙いは、導出した rule が native literal extension の仕事を構造的にやり直さないことである。

`nat_backed(n)` は、n 自身が Nat primitive、または直接親名が Nat primitive の auxiliary を判定し、このような定数から hot rule を作らない条件にも使う（`whnf.rs:15-27`, `whnf.rs:109-112`, `whnf.rs:198-209`）。

---

### 10. projection・quotient・recursor の簡約

#### 10.1 projection

出典: `src/value_checker/whnf.rs:228-243`。

```text
reduce_proj(idx,s):
    c = whnf(s)
    c が Str → str_to_ctor(c) → 再び whnf
    c が Const ctor application でなければ None
    ctor declaration でなければ None
    args.get(num_params + idx) を返す（なければ None）
```

whnf_core は返ってきた field に元 projection の spine `args` を適用してから core を続ける。projection が余分に application されている場合もここで処理できる。

#### 10.2 quotient eliminator

出典: `src/value_checker/whnf.rs:245-273`, `src/checker/env.rs:78-91`。

`reduce_rec` はまず `quot_major(n)` を調べる。対象は宣言種別が `Quot` で、 builtin 名が `quot_lift`/`quot_ind` のものだけである。

1. major position の引数が無ければ stuck。
2. major を完全 `whnf`。
3. major が `quot_mk` の `Neu::Const` で、引数数が `QUOT_MK_ARITY` と完全一致するか確認。
4. `args[QUOT_FN]` を `quot_mk` の最後の引数へ適用。
5. major の後ろに残っていた recursor/eliminator の extra args も適用。
6. どの条件も満たさなければ `None`。

予約名だけで簡約せず、`Declar::Quot` の検査を通す点まで必要である。

#### 10.3 inductive recursor: 分岐順が重要

出典: `src/value_checker/whnf.rs:275-417`。

```text
reduce_ind_rec(rec,ls,args):
  mi = rec.major_idx()
  major = args.get(mi) or return None

  rec.is_k なら:
    major = expose_ctor_when_k(rec,major)

  eta_major(...) が Some(m) なら:
    major = m
  そうでなければ:
    major = whnf(major)
    major が Nat → nat_to_ctor
    major が Str → str_to_ctor → whnf
    その他      → 対応 inductive が分かれば expose_ctor_when_structure

  major が Const ctor application でなければ None
  ctor に対応する rec rule を探し、なければ None
  major args が nfields 未満、または rec levels 数が違えば None

  rhs = rules[(rec.name,rule_index,ls)] または eval_at(...,rule.rhs)

  all = rec.args[
          0 .. num_params+num_motives+num_minors
        ]
      ++ ctor.args[末尾 nfields ..]
      ++ rec.args[major_index+1 ..]
  return apply(rhs,all)
```

constructor の parameter 群を RHS へ入れず、**末尾 fields**、recursor の後続引数を渡す。RHS cache は constructor 名だけでなく recursor 名、rule index、universe levels で key を取る。

##### η-expansion を WHNF 前に試す理由

`eta_major` は source コメントにある通り、通常の weak head normal form が作れない major でも recursor を進めるため、WHNF の前に structure-like constructor を合成する（`whnf.rs:335-365`）。

条件は次である。

- major は Nat/Str や既に constructor application ではない
- derivation 中に open major を処理していない
- rec から structure-like inductive と唯一 constructor が得られる
- recursor levels が `inductive uparams + 1`
- rec args から parameters を取り、各 field は `proj(ind,field,major)`
- constructor universe levels は recursor levels の先頭を落とす

`expose_ctor_when_structure` は WHNF 後の型誘導版で、major の型を推論・WHNF し、期待する inductive かつ Prop でない時だけ、parameters と projection fields から constructor を作る。parameter には major の型 arguments の先頭 `min(num_params, args.len)` 個を使い、fields には `eta_major` の即時簡約あり `proj` ではなく `Head::Proj` neutral を直接作って渡す（`whnf.rs:389-417`）。

`expose_ctor_when_k` は K の場合に、major の型、唯一 ctor を適用した値の型が def_eq であることを確認してから constructor を露出する。derivation 中の open 値では、placeholder 型を使うこれらの型依存変換を抑制する（`whnf.rs:367-387`）。

#### 10.4 literal を recursor 用 constructor に直す

- `0`: `Nat.zero`
- `n>0`: `Nat.succ (n-1)`。減算後の Nat は interner を通す
- String: Unicode scalar values を逆順にたどり、
  `String.ofList (List.cons Char (Char.ofNat code) ... (List.nil Char))`
  を構築

必要な builtin 名が無ければ `konst0`/`str_to_ctor` は reject。単純に stuck にしない（`whnf.rs:316-326`, `whnf.rs:419-467`）。

---

### 11. native Nat primitive と、進まない場合の fallback

出典: `src/value_checker/whnf.rs:469-518`, `src/checker/nat.rs:11-78`, `src/term/name.rs:40-105`。

`reduce_nat` の入口条件:

1. `Neu(Const(n,_),args)` である。
2. 引数が 1 または 2 個だけ（0 個、3 個以上は対象外）。
3. 名前に `NatRed` タグがある。
4. unary/binary の向きが arity と一致する。
5. 各 operand の `nat_val` が成功する。

`nat_val` は operand を完全 WHNF し、`K::Nat` か `Nat.zero` なら BigUint を返す。ここで operand が必要に応じて δ/WHNF され、同じ application の再入が起きうるため、`whnf` は loop 前にも stack guard を置いている。

native operations は `succ`, `add`, `sub`, `mul`, `div`, `mod`, `gcd`, `beq`, `ble`, bitwise `land/lor/xor`, `shiftLeft`, `shiftRight`, `pow`。比較だけ `Bool.true`/`Bool.false` を返し、その他は intern した Nat を返す。

Lean 的な特例:

- truncated subtraction: `x ≤ y` なら 0
- `div x 0 = 0`
- `mod x 0 = x`
- `0 << huge = 0`
- 右 shift が `u64` に収まらなければ 0
- shift left / pow の指数は最大 `2^24`
- pow は `bits(x) × exponent` が `2^26` bits を超えると native reduction を諦める

`unary`/`binary` が `None` を返した場合や operands が numeric にならない場合は、ここではエラーにせず `Ok(None)`。続く `whnf` が通常の δ展開へ進み、構造的な定義で処理できる。

---

### 12. δ展開、hot counter、lazy delta

#### 12.1 展開可能な宣言

`Declar::unfoldable()` が返すのは `Def(body,hint)` と `Thm(body)`（theorem は `Opaque` hint）だけ。`Declar::Opaque` を含むその他はここで展開しない。また、定数の universe levels 数が宣言の仮パラメータ数と一致しなければ展開しない（`src/term/decl.rs:107-136`, `whnf.rs:131-140`, `whnf.rs:167-184`）。

#### 12.2 `unfold(v,rules)` と delta cache

出典: `src/value_checker/whnf.rs:143-226`。

`delta[(n,ls)]` は `(f,Hot)` を持つ。`f` は宣言 body を `eval_at(uparams,ls)` した関数値で、個々の適用へ毎回 body eval しない。

```text
unfold_uncached(v,rules):
  v = Neu(Const(n,ls),args) でなければ (None,false)
  visible declaration、unfoldable body、正しい levels 数でなければ (None,false)

  delta entry:
    あれば Count(c) は !deriving の時だけ c++（開始時は次参照）
    なければ f = eval_at(uparams,ls,body)
              delta[(n,ls)] = (f,Count(1))

  rule を選ぶ:
    Rule(i) かつ rules=true                    → i
    Count(c) かつ rules=true かつ c≥32
      かつ !deriving かつ !nat_backed(n)        → derive(f,body) を実行
                                                delta entry を Rule/Never に更新
                                                Rule なら i
    その他                                      → なし

  rule i があり fire(i,args) が Some(r):
    derivecheck feature なら普通経路と照合
    return (Some(r), fired=true)

  それ以外:
    return (Some(apply(f,args)), fired=false)
```

`Hot::Never` はこの `(n,ls)` について再導出しない。Count は `unfold_uncached` に入った回数なので、`Val.memo.unfold` hit まで含めた全呼び出し回数ではない。

##### fired result を `Val.memo.unfold` に入れない理由

`whnf` では `rules=true` だが、conversion の lazy delta では `rules=false` で同じ `unfold` を使う。lazy delta は同 head の中間状態を見て引数比較するので、派生 rule が複数段を飛ばした結果を共有 cache から読むと観測状態が変わる。

そのため、

- 普通の one-step delta `apply(f,args)` や `None`: `memo.unfold = Some(result)` に保存
- 派生 rule が fire した結果: 保存しない

という非対称がある（`whnf.rs:136-165`）。

#### 12.3 conversion の lazy delta では派生 rule を使わない

出典: `src/value_checker/conv.rs:498-569`, `src/checker/env.rs:99-113`。

`lazy_delta(t,s)` は以下を繰り返す。

1. Nat の zero/succ offset を構造的に比較できるなら決定。
2. 両側 closed なら native Nat reduction を試し、片方が進めばもう片方と再比較。
3. 両側の `delta_hint` を得る。過去 4 個以内の展開前状態と「出会った」かも先に判定。
4. 片側だけ展開可能なら、その側を `unfold(rules=false)` して `whnf_core`。
5. 両側展開可能なら hint の優先順位で片側、同位なら必要なら両側を展開。
6. 同位・同じ Regular head・引数ありなら、両方を展開する前に bounded argument probe で def_eq を試す。
7. 展開後に `quick` equality を試す。

優先度は **Abbrev が先、Regular は大きい数が先、Opaque が最後**である。両方同じ `Opaque`/`Abbrev` は同位。

`remember` は Regular かつ非空 spine の展開前値を、左右を区別する flag 付きで**左右合計**最大 4 個まで保持する。片側が他方の過去の head に到着した時、levels と引数が比較できれば、無限に片方を追い続けず equality を成立させる（`conv.rs:45-58`, `conv.rs:548-590`）。

same-head argument probe は Regular head で 16384 steps、cheap head（Abbrev/Opaque）で 1024 steps。probe の budget 枯渇はトップレベルの `Rejected` ではなく「probe が証明できなかった」に潰し、その negative は `fail_cache` に入れる（`conv.rs:13-28`, `conv.rs:365-391`）。

---

### 13. `Value.memo`: epoch で無効化する4キャッシュ

出典: `src/value_checker/value.rs:26-43`, `mod.rs:121-190`。

```rust,ignore
struct Memo<'t> {
    epoch: Cell<u32>,
    whnf_core: Cell<Option<V<'t>>>,
    whnf: Cell<Option<V<'t>>>,
    unfold: Cell<Option<Option<V<'t>>>>,
    ty: Cell<Option<V<'t>>>,
}
```

- `whnf_core`, `whnf`, `ty`: `None` は未計算。
- `unfold`: 外側 `None` は未計算、`Some(None)` は展開不可の negative cache、`Some(Some(v))` は展開結果。
- `Vc::memo(v)` は `Memo.epoch == Vc.epoch` の時だけ読む。
- 初回アクセスなら arena に Memo を作り、別世代なら全 Cell を clear して epoch を更新する。
- `Vc::new` は global `AtomicU32` で新しい epoch を取る。u32 を使い切ると panic。
- Session が正常に declaration を suspend/resume する場合は同じ memo epoch を保存・復元し、monotonic な宣言列の下で値 memo も再利用する。

`Lazy.val` はこの4 memo とは独立している。固定した `(env,sub,e)` を eval する結果なので、同じ arena/環境で有効な値を `Cell` に直接保持する。一方、`Tables.lazies` は **Lazy object を intern する table** であり、declaration を跨ぐ durable set には入れない（`tables.rs:138-181`）。

---

### 14. `tables.rs` の全 table と役割

出典: `src/value_checker/tables.rs:103-145`。実装上は 25 個の論理 table が一つの `Tables` にまとまっている。`Mode` 別のものは2 table として数える。

| field | key → value | 実装・上限 | 主な用途 |
|---|---|---|---|
| `conv_locals` | `(binder depth, domain addr) → local` | `Logged` | sibling conversion scope の local 共有 |
| `eval_memo` | `(Expr,Sub,env addr) → V` | `Lossy<16>` | open syntax の exact eval |
| `eval_closed` | `(Expr,Sub) → V` | `Memo` | closed syntax の eval |
| `delta` | `(name,levels) → (function V,Hot)` | `FxHashMap` | body eval の共有・hot 管理 |
| `derived` | 3 Vec | unbounded logical vectors | rules/nodes/branches |
| `const_ty` | `(name,levels) → type V` | `FxHashMap` | 定数型の universe instance |
| `rules` | `(rec,rule index,levels) → RHS V` | `FxHashMap` | recursor RHS の eval |
| `support` | `Expr → Option<&[u16]>` | `FxHashMap` | wide exact support、None も cache |
| `arg_support` | `(name,arg count) → Rc<[bool]>` | `FxHashMap` | def_eq で比べる引数 |
| `infer_closed` | `(Expr,Sub) → Scoped` | 2 × `FxHashMap` | Check/Only を分離 |
| `infer_open` | `(Expr,Sub,env addr) → Scoped` | 2 × `Logged` | open type inference |
| `eval_proj` | `(Expr,Sub) → (Env,V)` | `Lossy<14>` | support projection eval |
| `infer_proj` | `(Expr,Sub) → Inferred` | `Lossy<14>` | support projection inference |
| `verdicts` | 2 value addresses → bool | custom hash table | 証明済み equal/unequal |
| `fail_cache` | 2 addresses → `()` | `LoggedSet` | argument probe の失敗 |
| `hc` | `HKey ↔ Val` | 2 × `Set` | open/closed 別値 interner |
| `neus` | cached hash + head + spine | `HashTable` | neutral interning |
| `envs` | `(value addr,env addr) → Env` | 2 × `Lossy<16>` | env node push |
| `insts` | `(Pi addr,arg addr) → V` | `Lossy<16>` | untyped codomain instantiate |
| `prunes` | `(env addr,mask) → Env` | `Lossy<12>` | 32-bit support trimming |
| `frames` | pointer slice `Ptrs` → Env | 2 × `Logged` | canonical dense frames |
| `lazies` | `(env,sub,expr)` 相当 | 2 × `Set` | Lazy object interning |
| `nats` | BigUint hash/value | `HashTable` | Nat interning |

`infer_closed`/`infer_open` を Mode ごとに分ける理由は、unchecked type（Only）が checked query の答えにならないようにするためである（`tables.rs:63-101`）。

#### 14.1 `Memo`: probe hash を挿入へ渡す

`Memo<K,V>` は `hashbrown::HashTable<(K,V)>`。`probe_hashed` は hit なら値、miss なら同じ `h` を `Err(h)` で返し、miss 側は再計算せず `insert_new(h,...)` する。caller は評価の間に同じ key を再訪しないという前提で、probe で求めた slot hash を使い回す（`tables.rs:329-410`, `eval.rs:246-267`）。

#### 14.2 `Logged`: 軽い table は全体 clear より個別 remove

最初の最大 16 keys を log する。empty 時、

- `map.len <= log.len` なら log から順に remove
- 大きければ `clear`
- `keep` を超える容量なら `shrink_to(keep)`

を選ぶ。大きな table の全 slot clear と、小さな table の一括破棄を避ける工夫である（`tables.rs:282-284`, `tables.rs:412-465`）。

#### 14.3 `Lossy`: 1 hash slot、衝突時 eviction、epoch clear

出典: `src/value_checker/tables.rs:469-579`。

```rust,ignore
struct Lossy<K,V,const BITS:u32> {
    slots: Vec<(u32, Option<(K,V)>)>,
    live: usize,
    grow_at: usize,
    epoch: u32,
}
```

- `slot = hash & (len-1)` の direct mapped associative cache。
- slot が current epoch で key 一致の時だけ hit。
- collision insert は古い値を evict し、新しい値を置く。長時間走っても最近の結果だけを保つ。
- 初期容量は 1024、75% live で 2 倍まで grow。`BITS` 上限後は grow せず上書き。
- 通常の upper bounds: `2^16=65536`, `2^14=16384`, `2^12=4096` slots。
- `cap_tables(bits)` は全 lossy table の今後の growth に cap を設ける。既存の大きな table を即座に縮めるものではない。
- grow 時には current epoch の値だけ再挿入するが、同じ slot に衝突して落ちるものもある。
- empty は原則 `epoch++` だけでよく、slots を走査しない。u32 wrap で 0 になった時だけ全 slot を stale sentinel にする。
- 巨大 table は `keep` と `2^16` の大きい方を超えていれば Vec を解放する。

この table は永続的な「全結果の写像」ではなく、**sound だが結果を忘れてよい cache**である。hit には key equality が必ず要り、hash 一致だけで返してはいけない。

#### 14.4 `Set` と cached hash tables

`Set` は `(hash,&T)` の完全 HashTable として最大 16 entries を log し、key equality は caller が行う。`Val` の `HKey` を毎回保存せず再構成できるのも、この形式である。

`neus` と `nats` は hash を値と一緒に保存する。再 hash のたびに全 spine や巨大 BigUint を歩かない（`tables.rs:582-629`, `intern.rs:157-200`, `whnf.rs:428-447`）。

#### 14.5 `Verdicts`: 対称ペアを1 entry に

値 address を `(min,max)` に正規化し、大きい方の下位 1 bit に equality verdict を詰める。`Val` の alignment ≥ 2 を assert している。逆順 query も同じ entry、同じ hash で答える（`tables.rs:669-730`）。

unequal も保存するが、budget 枯渇や probe の「決められなかった」を unequal として保存しない。conversion 側でも equality か、確立した non-lambda の non-equality だけを入れる（`conv.rs:87-106`）。

---

### 15. table の寿命、pool、durable state

#### 15.1 declaration を跨いで残すもの

`Tables::durable()` では `fail_cache` と `lazies` だけを scoped table として分離し、他はまとめて返す。これにより eval cache、値インターナー、環境、delta/derived rules、const/recursor rules、conversion verdicts などを、単調に増える宣言列に対して再利用する（`tables.rs:125-185`）。

成立条件はソースコメントの通り、

- core は現在の宣言 limit より下の store しか読まない
- Session は後ろの宣言から前へ戻らず、後の index へ進む
- failure/fallback 時には durable state を破棄する
- checked type は依存した universe parameters を `Scoped` に保持する
- negative verdict は確立した不等号だけで、budget failure は残さない

である（`mod.rs:357-370`, `tables.rs:138-146`, `infer.rs` の `Scoped` 利用）。

#### 15.2 `Session::State`

`State` は arena epoch、最後に成功した宣言 index、値 memo epoch、次 local ID、`Ctx`,`Tables` を保存する。resume 時に保存 epoch と現在の arena epoch が一致することを assert してから、erase していた lifetime を戻す（`session.rs:35-88`）。

成功時だけ `State::suspend`。失敗した checker は pool へ返し、必要なら arena exhaustion fallback は reset して別 checker で検査する。直前の state が使えるのは `last < idx` かつ `next_local < 2^31` の時だけである（`session.rs:91-175`）。

#### 15.3 pool と lifetime erase の安全性

`Vc::drop` は `Tables::recycle()` で全 table を空にし、thread-local `POOL` に1個だけ保存する。`Spare(Tables<'static>)` への `transmute` は、exhaustive destructure で全 table が空になった後に限られる。`revive` もこの `Spare` からだけ作る（`tables.rs:187-279`, `tables.rs:743-745`, `mod.rs:114-119`）。

cache に arena 参照が残ったまま lifetime を erase すると dangling pointer になるため、「destruct し忘れた新 table」まで含めて `swap_scoped`, `recycle_below`, `footprint` を exhaustive にしているのは重要な保守設計である。

---

### 16. budget と失敗処理

出典: `src/value_checker/mod.rs:47-50`, `mod.rs:193-270`, `src/term/outcome.rs:1-52`。

- `steps_left`: work budget。主要な eval/WHNF/代入走査で `tick`。
- `stack_floor`: recursion 前後の `guard` が stack 枯渇を検査して `Declined(Stack)`。
- `base = arena.used_bytes()`: checker ごとの増分を測り、arena limit 超過で `Declined(Arena)`。
- arena 使用量は tick fast path では毎回読まず、1024 tick 間隔の slow path で検査する。
- `probe_outer` が Some の独立 probe/derivation 内で work が尽きた時は、`Failure` を記録せず `Stop` だけを返す。呼び出し側が「証明/導出できなかった」と解釈できるようにする。
- 通常の top-level で尽きた時は `Declined(Work)`。
- `reject`/`internal` は cold path で `Vc.fail` に文字列を保存し、`Stop` を返す。

これらの `Err(Stop)` と、単に簡約規則が適用できない `Ok(None)` を分けないと、stuck term を不正入力として reject したり、resource failure を equality false と誤記憶したりする。

---

### 17. hot definition から派生する最適化簡約規則

ここは `derive.rs` だけでなく、`whnf.rs::unfold_uncached`、値代入 `subst`、WHNF、def_eq と一体である。

#### 17.1 基本的な考え方

ソース冒頭の不変条件を式で書くと、arity `a` の hot definition `f` について、

1. fresh locals `x0,...,x(a-1)` を用意して `f x̄` を評価・WHNF する。
2. recursor が local `xi` を major として待っていれば、各 constructor `C` について `xi = C fields` と置く。
3. 置き換えた各 case を再帰探索し、guard tree を作る。
4. 葉には、その case の open reduct を template として保存する。
5. 実呼び出しでは guard に一致した constructor args を binding し、template に `subst` を一度適用する。

簡約が代入と可換なので、葉 `r[σ]` は元の呼び出し `f args` の reduct になる。サイズ制限内でこれを木として持ち、毎回 body を WHNF でたどる代わりに、constructor を見て直接葉へ跳ぶ（`derive.rs:1-6`）。

#### 17.2 データ構造

出典: `src/value_checker/tables.rs:18-57`, `derive.rs:26-35`。

```rust,ignore
struct Rule {
    arity: u16,
    id0: u32,   // 導出時の最初の引数 local ID
    root: u32,  // derived.nodes の index
}

enum Node<'t> {
    Leaf(Option<V<'t>>),            // None は大きすぎて template にしない
    Split { slot:u16, start:u32, len:u16 },
}

struct Branch<'t> {
    ctor: NamePtr<'t>,
    ls: LevelsPtr<'t>,
    nargs: u16,
    id0: u32,  // この constructor の最初の param/field local ID
    node: u32, // 子 Node
}

struct Slot<'t> {
    id: u32,
    local: V<'t>,
    split: Option<(constructor_head, first_field_slot, field_slot_count)>,
}
```

`slots` は derivation の現在 path で使う論理環境でもある。元の arity 引数から始まり、constructor の `num_params + num_fields` locals を append する。nested case では fields が再帰的に split されうる。

#### 17.3 制限値

出典: `src/value_checker/derive.rs:16-24`。

| 定数 | 値 | 超えた時 |
|---|---:|---|
| `HOT` | 32 | delta Count がこの回数以上で derivation を試す |
| `MAX_DERIVATIONS` | 256 | 1 `Vc` で 256 回試した後は `Hot::Never` |
| derivation `BUDGET` | 65536 | 外側残量との min を独立 work budget にする |
| `MAX_ARITY` | 16 | 0 か 17 以上の先頭 λ数は対象外 |
| `MAX_SPLITS` | 3 | constructor split の深さを 3 まで |
| `MAX_CTORS` | 8 | 9 constructors 以上の型では split せず葉 |
| `MAX_NODES` | 64 | 1 rule 当たりの探索 node 上限 |
| `TEMPLATE_NODES` | 256 | open template 概算サイズが超える葉は `Leaf(None)` |
| `BLOCKER_DEPTH` | 8 | rec/projection chain をたどる上限 |

#### 17.4 `derive`: budget と rollback を含む手順

出典: `src/value_checker/derive.rs:37-90`。

```text
derive(f,body):
  arity = body 先頭の連続 Expr::Lam の数
  arity==0 か arity>16 か derivations>=256 → Hot::Never
  derivations++

  outer = steps_left
  budget = min(outer,65536)
  old_probe_outer = probe_outer.replace(outer)
  steps_left = budget
  deriving = true

  id0 = next_local + 1
  slots = arity 個の fresh_local(dummy), 全て split=None
  saved = (nodes.len, branches.len)

  result = explore(f,arity,slots,depth=0,base=saved.nodes)

  deriving = false
  steps_left = outer - (budget - steps_left)  // 実際に使った分だけ差し引く
  probe_outer = old_probe_outer

  result が Ok(root) かつ nodes[root] != Leaf(None) なら成功:
    rules.push(Rule{arity,id0,root})
    return Hot::Rule(rule_index)

  そうでなければ:
    fail = None
    nodes/branches を saved size へ truncate
    return Hot::Never
```

`Ok(Hot::Never)` は checker 全体を失敗させない。探索中の `Err(Stop)` も optimization 不成功として畳み、`fail` を消して通常 delta に戻る。新しい Rule は成功時にしか push しない。Arena 内に作った値までは rollback しないため、derivation には独立 budget がある。

#### 17.5 `explore`: 葉を先に評価し、さらに split 可能か調べる

出典: `src/value_checker/derive.rs:92-169`, `derive.rs:176-185`。

```text
explore(f,arity,slots,depth,base):
  if nodes.len-base >= 64: Err(Stop)

  args[i] = resolve(slots,i) for i<arity
  app = apply(f,args)
  r = whnf(app)

  split = depth<3 ? blocker(r,slots) : None
  leaf = Leaf(template_size(r)<=256 ? Some(r) : None)

  blocker がない → return node(leaf)

  rec から対応 Declar::Ind が取れなければ → node(leaf)
  constructor levels を作れなければ           → node(leaf)
  constructors > 8                           → node(leaf)

  branches = []
  for ctor in ind.ctors:
    constructor declaration が取れなければ → node(leaf)
    n = num_params + num_fields
    k = slots.len
    n 個の fresh_local(dummy) を append
    slots[s].split = Some(Const(ctor,cls),k,n)
    child = explore(f,arity,slots,depth+1,base)
    slots[s].split = None
    id0 = n>0 ? slots[k].id : 0
    slots.truncate(k)
    branches.push(Branch{ctor,ls:cls,nargs:n,id0,node:child})

  start = derived.branches.len
  derived.branches.extend(branches)
  return node(Split{slot:s,start,len})
```

`resolve(i)` は unsplit なら元 local、split 済みならその constructor の field slots を再帰 resolve して `apply(constructor_head,fields)` する。nested split の substitution を直接 `subst` せず、値の constructor application として組み直す点が重要である。

constructor levels `cls` は recursor levels `ls` と inductive universe 数 `nl` から、

- `ls.len == nl`: そのまま `ls`
- `ls.len == nl+1`: `ls[1..]`（recursor 側の extra universe を落とす）
- それ以外: split を諦めて葉

とする。各 branch は同じ `cls` pointer を持ち、runtime guard は levels の一致も検査する。

#### 17.6 `blocker`: どの local を split するか

出典: `src/value_checker/derive.rs:188-215`。

最大 8 回、現在の `r` を見る。

```text
r = Neu(Const(c,ls),args):
    c が Rec でない → None
    m = args.get(rec.major_idx()) なければ None
    m = whnf(m)
    m が Local(id,ty,None) で spine 空:
        slots から同じ id かつ split=None を線形探索
        見つかれば (slot_index,rec,ls)、なければ None
    そうでなければ r=m にして続行

r = Neu(Proj(_,_,s),_):
    r = whnf(s) として続行

その他:
    None
```

単に最終 WHNF が local であることだけを見るのではなく、recursor の major、またはその major がさらに recursor/projection を経由して待つ local をたどる。既に split 済みの slot は二度選ばない。

#### 17.7 template size

`template_size` は closed value なら 0 のまま即 return し、open node だけを number する。`Neu` は spine と projection の struct、`Pi` は domain と closure env の `size`、`Lam` は Lazy domain env と body env の size を加える。body expression の大きさを式木として測るのではなく、代入が歩く値グラフを概算する（`derive.rs:290-312`）。

上限を超えた葉は `Leaf(None)` になり、runtime にその枝へ到達しても derived fire は miss して普通 delta に戻る。root 全体が `Leaf(None)` の場合だけ、そもそも Rule を作らない。

#### 17.8 `fire`: runtime guard tree の実行

出典: `src/value_checker/derive.rs:217-245`。

```text
fire(rule_index,args):
  {arity,id0,root} = rules[rule_index]
  args.len < arity → None

  bind = [(id0+i,args[i]) for i=0..arity]
  node = root
  loop:
    node が Leaf(None)       → miss
    node が Leaf(Some(t))    → v = subst(bind,t)
                               return Some(apply(v,args[arity..]))
    node が Split{slot,...}  → v = whnf(bind[slot].1)
                               guard_match(...) で次 branch が無ければ miss
                               あれば node=その子
```

arity を超える実引数は template 代入後に再度 `apply` するため、部分適用と余剰適用を区別できる。guard miss は `Ok(None)` で、元の `f args` の普通 delta へ必ず fallback する。

`bind` の位置と derivation 中 `slots` の位置は同じ path 順序である必要がある。元引数、次に通過した constructor fields、という append 順を変えてはいけない。

#### 17.9 `guard_match`: Nat は仮想 constructor として扱う

出典: `src/value_checker/derive.rs:246-287`。

1. String なら `str_to_ctor` してから `whnf`。
2. Nat なら 0 は `Nat.zero`、非零は `Nat.succ` の名前を選ぶ。builtin が無ければ miss。
3. 通常は `Neu(Const(c,ls),args)` だけを constructor candidate とする。
4. 現在の branch range（最大8）を線形探索して同じ ctor を探す。
5. Nat の場合は、非零の時だけ predecessor `n-1` を `b.id0` に bind し、その branch の子 node を返す。zero には field binding を追加しない。どちらも通常 constructor の levels/args 数検査を通らない。
6. 通常 constructor は **`b.ls == ls` かつ `args.len == b.nargs` の完全一致**が必要。
7. 各 constructor arg を `(b.id0+j,args[j])` として `bind` に追加する。

Nat は実際に `Nat.succ` neutral を作らず、BigUint のまま predecessor binding を済ませる special fast path である。Nat 以外で args が不足/余剰していれば guard は適用しない。

#### 17.10 `derivecheck`: 最適化経路と通常経路の照合

`derivecheck` は Cargo feature（`Cargo.toml:8-14`）で有効化する。派生 rule fire が成功した各回で、

```rust,ignore
let u = self.apply(f, args)?;       // 通常の evaluated body を使う経路
assert!(
    self.deriving || self.def_eq(r, u)?,
    "derived rule for {n} disagrees"
);
```

を実行する（`whnf.rs:212-223`）。

- 通常時は `r == derived result` と `u == body application` を def_eq し、不一致なら release でも `assert!` で panic。
- `def_eq` 自体が `Err` なら `?` で伝播する。
- 別 rule の derivation 内で fire した時は dummy type/open local を使うため、assert の def_eq 部は short-circuit で skip する。ただし `u` の適用自体は行う。
- CI は `--features derivecheck` で verdict/mutation tests を呼ぶ設定を持つ（`.github/workflows/ci.yml:31`）。

この監査は完全一致の高速化を信用しすぎないためのものであり、rule template/guard の変更時にはとくに重要である。

---

### 18. 再実装のための推奨順序

以下の順なら、各段階で意味論と最適化を切り分けやすい。元実装と同じ性能を狙う場合もこの依存順が必要である。

#### 段階 1: 値と環境の意味論

1. arena 所有の `Val`, `ExprPtr`, `LevelsPtr`, immutable slice を用意する。
2. `K`, `Head`, `Env::{Nil,Node,Frame}`, `Clo`, `Lazy`, `Sub` を実装する。
3. `Env.get/push/iter` の latest-first index と、`base/depth` を確立する。
4. `fresh_local` の単調 ID、`open=false` の「local が無い」という意味を保つ。
5. まず cache なしで `eval`, `apply`, `inst`, `force`, `proj` を作る。`typed` closure の eval/infer 分岐を先に正しくする。

#### 段階 2: WHNF と primitive

1. `whnf_core` を `whnf` より先に分離する。
2. `proj → quotient → inductive recursor` の簡約条件を `Option` で実装し、stuck と失敗を区別する。
3. recursor では major index、RHS 引数の prefix/fields/suffix、levels 数の確認を再現する。
4. `whnf` loop に native Nat → δの順を実装し、Nat/String を constructor 形へ暴露する。
5. structure eta/K を derivation 中の open local で抑制する。
6. literal primitive の `None` は fatal error にせず、普通 δへ落とす。

#### 段階 3: sharing と cache

1. `HKey`、neutral spine、`Ptrs` による pointer hash/equality を実装する。
2. `open/closed` を key の一部として扱う。
3. closed/open eval key、delta/RHS/const type cache を加える。成功値だけを cache する。
4. support trimming、environment agree を入れ、wide/unknown support では元 env を保持する。
5. 64 node run を frame へ collapse し、長い β-chain の lookup を抑える。
6. value memo の `whnf_core/whnf/unfold/ty` を加える。派生 fire 結果を `unfold` memo に入れない。
7. Lossy table は key equality を犠牲にせず、単に忘れて再計算できることを保つ。

#### 段階 4: Session と派生 rule

1. declaration limit が単調に進む Session を作り、durable state と arena reset を epoch で結ぶ。
2. local ID、value memo epoch、durable table を resume 時に戻す。
3. hot Count、fresh-local exploration、blocker、guard tree、template subst、fallback を実装する。
4. `deriving` 中の Nat と type-directed constructor exposure の抑制を入れる。
5. 最後に `derivecheck` で derived result と通常 body application を全 fire で比較できるようにする。
6. table pool を入れるのは、全 arena 参照を確実に空にできるようになってからにする。

---

### 19. 必須不変条件のチェックリスト

実装の読み替えや単純化で失われやすい条件を、最後に列挙する。

#### 値・環境

- [ ] `open=false` は「local が無い」ことを本当に保証し、`open=true` は over-approximation を許す。
- [ ] local ID は少なくとも durable state と共有する期間は一意で、復元後も続きから採番する。
- [ ] `Env` の index 0 が最新で、frame collapse/trim/agree のどれも順序を変えない。
- [ ] closure の正体は `(trimmed env, universe Sub, body Expr, typed)`。identity Sub は正規化する。
- [ ] `Clo.typed=true` の body 型を返す経路と、false の値評価を混同しない。
- [ ] 未変更の zeta/subst subgraph は同じ pointer を返し、必要な部分だけ再構築する。

#### WHNF・簡約

- [ ] `eval`/`force` は完全 WHNF を約束しない。
- [ ] `whnf_core` の root δ/root Nat と、完全 `whnf` の loop を区別する。
- [ ] rigid local、Sort、Pi、Lam、Nat、Str の early return を保ち、lambda body まで正規化しない。
- [ ] stuck は neutral と `Ok(None)` で表し、reject/budget `Err(Stop)` と分ける。
- [ ] recursor の universe 数・major arity・field 数を確かめてから RHS を適用する。
- [ ] Nat/String は recursor/guard でだけ必要に応じて constructor 形へ変換し、native Nat を全面展開しない。
- [ ] derived rule 使用時と lazy delta 使用時の `rules` flag を分ける。
- [ ] fired result を common `memo.unfold` に入れない。

#### cache・寿命

- [ ] closed eval は `(e,sub)`、open exact eval は `(e,sub,env.addr)`。projection hit は support 上の pointer一致を別に検査する。
- [ ] pointer identity は cache/肯定 shortcut に使えるが、論理等価性の完全な判定にはしない。
- [ ] lossy collision は結果の喪失であり、false や rejection ではない。
- [ ] cache には成功結果だけを入れ、budget failure を unequal や永続失敗として記憶しない。
- [ ] value memo epoch、lossy clear epoch、arena epoch の3種を区別する。
- [ ] durable state は monotonic declaration order かつ未 reset の同じ arena に限る。
- [ ] pool の lifetime erase 前に全 table を空にする。

#### 派生 rule

- [ ] fresh locals の dummy 型で型依存 η/K を勝手に働かせない。
- [ ] split slot は未 split local だけで、探索 path の slots と runtime bind の順序を一致させる。
- [ ] constructor level instance と全引数数を guard で検査する。
- [ ] Nat 非零 branch には predecessor を bind する。
- [ ] `Leaf(None)`、不足 arity、guard mismatch は通常 delta に戻す。
- [ ] derivation budget/サイズ失敗は `Hot::Never` と nodes/branches rollback で処理し、checker 本体の成功を壊さない。
- [ ] 派生結果には余剰実引数を再適用する。
- [ ] `derivecheck` では dummy を使う derivation 内だけ def_eq assert を skip する実装意図を保つ。

---

### 20. 主要ソース索引

| 内容 | 主な出典 |
|---|---|
| 値・Head・Clo・Lazy・Sub | `src/value_checker/value.rs:7-90` |
| Env node/frame/get/iter | `src/value_checker/value.rs:93-249` |
| 値 memo | `src/value_checker/value.rs:26-43`, `mod.rs:164-190` |
| 値と neutral の interning | `src/value_checker/intern.rs:11-200` |
| eval cache と syntax 分岐 | `src/value_checker/eval.rs:87-267` |
| application fast/wide spine | `src/value_checker/eval.rs:168-193`, `279-314` |
| zeta/substitution | `src/value_checker/eval.rs:337-461` |
| env trimming/support | `src/value_checker/eval.rs:463-548`, `632-816` |
| force/inst/apply | `src/value_checker/eval.rs:560-629` |
| core/full WHNF | `src/value_checker/whnf.rs:31-129` |
| delta/hot/derivecheck | `src/value_checker/whnf.rs:131-226` |
| recursor/η/K/literal conversion | `src/value_checker/whnf.rs:228-518` |
| lazy delta strategy | `src/value_checker/conv.rs:365-590` |
| derive/explore/blocker | `src/value_checker/derive.rs:37-215` |
| fire/guard/template | `src/value_checker/derive.rs:217-312` |
| table inventory/lifetime | `src/value_checker/tables.rs:103-279` |
| Memo/Logged/Lossy/Set | `src/value_checker/tables.rs:282-665` |
| verdict table/pool | `src/value_checker/tables.rs:669-745` |
| checker state/budget/local | `src/value_checker/mod.rs:79-161`, `193-370` |
| durable session | `src/value_checker/session.rs:35-175` |
| backing arena | `src/term/arena.rs:11-79` |
| failure model | `src/term/outcome.rs:1-52` |
| native Nat semantics | `src/checker/nat.rs:11-78` |

## nano-lean `value_checker`：型推論・定義等価性・宣言検査の再実装ノート

対象は `reference/nano-lean/src/value_checker/`、特に `infer.rs`、`conv.rs`、`decl.rs`。以下の行番号はすべて `reference/nano-lean/` を根とする。アルゴリズムの順序まで再現できるよう、意味論に必要な処理と、あってもなくても結果は同じだが性能を左右する処理を分けて記す。

### 0. 全体像と最重要不変条件

この検査器は、項を直接再帰的に正規化するのではなく、次の NbE 風の値を対象に型推論と定義等価性判定を行う。

```text
V = Sort(level)
  | Pi(domain_value, closure)
  | Lam(lazy_domain, closure)
  | Neu(neutral_head, argument_values[])
  | Nat(big_uint)
  | Str(string)

Head = Local(unique_id, type_value, optional_let_value)
     | Const(name, universe_levels)
     | Proj(structure_name, field_index, source_value)

Clo = { env, universe_substitution, body_expr, typed }
```

`typed=false` の closure の `inst` は本体を `eval` し、`typed=true` の closure は本体を `Mode::Only` で `infer` する。後者は「ラムダの型」の codomain を表し、一度推論した本体の型を遅延インスタンス化する。出典は `src/value_checker/value.rs:9-75`、`src/value_checker/eval.rs:564-580` である。

再実装で守るべき不変条件は次の通り。

1. **`Local` の ID は一度も再利用しない。** sibling の binder では `(depth, domain pointer)` から canonical local を再利用してもよいが、nested scope では depth を変える。`src/value_checker/conv.rs:184-207`。
2. **`Env` は de Bruijn index 0 が最新束縛になる。** cache key に使う `env.key()` は環境の「内容のハッシュ」ではなく、intern された環境オブジェクトの同一性である。したがって環境構築・trim・intern を一貫させる。`src/value_checker/value.rs:83-229`。
3. **closure の `typed` も構造同一性の一部。** body・universe substitution・環境が同じでも、評価用 closure と型推論用 closure を混同しない。`src/value_checker/conv.rs:43-61`。
4. **`open` は local を含みうることの上近似。** closed value の Nat 縮約などにはこれを使う。厳密である必要はないが、偽の closed を付けてはいけない。`src/value_checker/value.rs:9-16`。
5. **投機的な「引数を比べれば同じ head を unfold せずに済む」という判定の失敗は、絶対に全体的な非等価へ格上げしない。** 必ず delta・eta 等へ fallback する。`src/value_checker/conv.rs:245-314,361-389`。
6. **work budget による投機打ち切りと、入力の reject・内部不変条件違反を区別する。** `R<T>=Result<T,Stop>` は制御フローであり、実際の失敗理由は checker の `fail` に保持する。`src/term/outcome.rs:1-52`、`src/value_checker/mod.rs:197-273`。

### 1. 型推論 (`infer.rs`)

#### 1.1 入口と二段構え

公開内部 API は `infer(env, sub, expr, mode) -> R<V>` で、semantic value の型を返す。戻り値は syntax の `ExprPtr` ではない。

```text
infer(e):
    t = infer_fast(e)             # guard と cache hit、miss なら infer_slow
    optional memocheck: 別経路で t を監査
    return t

infer_fast(e):
    stack guard
    if e is Var:
        env[idx] が無ければ reject
        plain local なら保存済みの型、それ以外は type_of(value)
    closed expr:
        Check cache を (e, sub) で引く
    open expr:
        Check cache を (e, sub, env.key) で引く
        必要なら Only cache も引く
    hit なら tick も slow frame も作らず返す
    otherwise infer_slow
```

`Mode::Check` は項自体の well-formedness も検査する。`Mode::Only` は既に型付きと分かった値から型を取り出すための経路で、引数・本体・let 注釈の再検査を省く。ただし、型を構成するために必要な宣言の存在、宇宙引数の個数、Pi への適用、projection の構造検査などは残る。**Only の hit を Check の答えに使ってはいけない**が、Check の結果は Only の問いにも使える。出典は `src/value_checker/infer.rs:188-248,333-379`、`src/value_checker/tables.rs:62-89`。

`infer_slow` は入口で `tick()` を行う。hit 時には `infer_fast` の `guard()` だけで済ませる設計である。

#### 1.2 semantic value の型：`type_of`

`type_of(v)` は value に付いた per-checker memo `ty` を最初に見て、miss 時に `tick` と stack guard を行う。種別ごとの計算は次の通り。`src/value_checker/infer.rs:46-96`。

| value | 型の計算 |
|---|---|
| `Sort(l)` | `Sort(succ l)` |
| `Nat(_)` | 組込み `Nat`。その型が `Sort(1)` と定義等価であることも確かめる |
| `Str(_)` | 組込み `String`。同様に `Sort(1)` を確かめる |
| `Pi(d,c)` | `d : Sort(s1)`、canonical local `x:d` の下で `c[x] : Sort(s2)` を調べ、`Sort(imax(s1,s2))` |
| `Lam(d,c)` | lazy domain を force し、closure を `typed=true` にした `Pi(d,c)` を作る |
| `Neu(head,args)` | head の型を作り、各引数で Pi codomain を逐次 instantiate する |

neutral head の初期型は次で決まる。

- `Local(_,ty,_)`：保存された `ty`。
- `Const(n,ls)`：宣言型に宇宙代入を施した `const_type(n,ls)`。
- `Proj(n,i,s)`：後述の `proj_type(n,i,s)`。

適用途中では、現在の型が既に `Pi` ならそのまま、そうでなければ `whnf` して `Pi` にする。`Pi` でなければ `"expected a function type"` で reject する。ここでは引数型を比べ直さない。semantic value の適用は、構築元のチェック済み型推論によって妥当とみなすためである。

補助関数の意味も重要である。

- `ensure_sort(t)`：`t` が直接 `Sort(l)` なら `l`、そうでなければ `whnf(t)` を見て、Sort 以外は `"expected a sort"`。`infer.rs:14-22`。
- `is_prop(ty)`：**`ty` という型が Prop か**を調べる。つまり `type_of(ty)` を `whnf` し、`Sort(l)` かつ `l = 0` を判定する。`infer.rs:24-34`。
- `literal_type`：組込み名が無ければ `"missing builtin constant"`、偽装された組込み型なら `"invalid literal type"`。`infer.rs:36-44`。

#### 1.3 projection の型計算と Prop からの取り出し制限

projection は単に constructor argument の位置を読むだけでは済まない。field の型は structure パラメータと先行する依存 field に依存しうるため、constructor の型を telescope として歩く。中心部 `infer.rs:98-139` の手順は以下である。

```text
proj_type(S, i, s):
    st  = type_of(s)
    source_is_prop = is_prop(st)
    st  = whnf(st)
    require st == Const(I, levels) applied to exactly I.num_params args
    require I == S
    require projectable(S) == (inductive I, constructor C)

    r = const_type(C, levels)
    r = r applied/instantiated by all structure parameters

    for j in 0 .. i-1:
        require whnf(r) == Pi(domain_j, clo_j)
        if clo_j's body actually reads this field:
            require !source_is_prop OR is_prop(domain_j)
            actual_j = Proj(S, j, s)
            r = inst(clo_j, actual_j)
        else:
            r = inst(clo_j, dummy)

    require whnf(r) == Pi(domain_i, _)
    require !source_is_prop OR is_prop(domain_i)
    return domain_i
```

従って実装すべき検査は次の四系統である。

1. structure 名が source の型と一致すること。
2. source 型がちょうど parameter 列まで適用された単一 constructor・index なしの structure であること。
3. 指定 field まで constructor telescope が続くこと。
4. source が Prop の場合、取り出す field の型も Prop であること。さらに、後の field 型を決めるために実際に読む先行 field についても同じ制約を課す。

`reads_arg` は support bitmask で正確に index 0 を見るか、wide support では計算済み support、それも無理なら syntax traversal を使う。読まない field には `dummy` を代入し、無駄な projection を評価しない。`src/value_checker/eval.rs:581-596`。

`projectable` の判定は `single_ctor`（constructor が一つ、`num_indices=0`）に加え、format に flags があれば `PROJECTIONS` を必須とする。旧形式で flags が無ければ許可する。`structure_like` は eta 用の別判定で、flags があれば `ETA`、無ければ非再帰型だけを許可する。両者を混同してはいけない。`src/checker/env.rs:34-67`。

評価側は、型検査済みという前提でprojectionを簡約する。`reduce_proj` は source を `whnf` し、String literal なら `String.ofList` 形式に変換してから、constructor application の `num_params + idx` 番目を返す。既に constructor head なら `proj()` 自体も同じ場所を即座に返す。stuck なら `Head::Proj` を残す。`src/value_checker/whnf.rs:229-243`、`src/value_checker/eval.rs:548-560`。

#### 1.4 syntax ごとの `infer_slow`

以下は `src/value_checker/infer.rs:380-505` の全 case を、検査の順序を保ってまとめたものである。

##### `Var` / `Local`

- `Var idx` は fast path と同じく `env.get(idx)` し、無ければ `"unexpected bound variable"`、あれば `type_of`。
- import 済み syntax に semantic な `Local` が現れるのは想定外で、`"unexpected local in syntax"`。

##### `Sort(level)`

1. Check なら `check_level(level)` で宇宙パラメータの scope を検査。
2. `sub` で宇宙代入。
3. `succ` を取って `Sort(succ level')` を返す。

##### `Const(name, levels)`

1. 現在の `limit` で見える宣言か確認し、無ければ unknown constant。
2. universe 引数の個数が宣言の `uparams` と一致するか検査。
3. Check なら各 level を `check_level`。
4. 宇宙代入した列で `const_type(name,levels)`。

`Vc::declar` は `name.decl_idx() < self.limit` のものだけ返す。したがって現在・未来の宣言を誤って参照できず、accepted declaration の cache だけを宣言 index の増加と共に再利用できる。`src/value_checker/mod.rs:351-361`。

##### `Lam(ty,body)`

1. domain `d=eval(env,sub,ty)`。
2. Check なら `infer(ty)` が Sort であることを確認し、canonical local を一つ積んで `infer(body,Check)` も行う。
3. 結果は `Pi(d, Clo{env,sub,body,typed:true})`。

Check 時に本体の型を一旦計算するが、ここで返す Pi の codomain をすぐ全て代入せず、typed closure として残すのが要点である。

##### `Pi(ty,body)`

1. domain 注釈を推論して Sort から `s1` を得る。
2. domain value を eval。
3. canonical local の下で body を推論し、Sort から `s2` を得る。
4. `Sort(imax(s1,s2))`。

##### `Let`

通常の let（Only の場合、または注釈が syntax 上 `Nat` でない場合）：

1. Check なら注釈が Sort、value の推論型が注釈の eval と定義等価かを検査。
2. value を eval して env に push し、body を同じ mode で推論。

Check かつ `Nat` 注釈の let だけ特別扱いする。

1. 上記の注釈・value の検査はすべて行う。
2. value 自体を直接 body に代入せず、`x=local(type,Some(value))` を env に積む。
3. body の型 `t` を推論した後、`zeta(x,value,t)` で型に残った local だけを置換する。

`Head::Local` の optional value は head で必要になった時に `whnf_core` が unfold する。これにより閉じた Nat literal folding のために body 全体で値を早く曝露しない。出典は `infer.rs:457-488`、`value.rs:54-56`、`whnf.rs:55-65`。

##### `Proj(name,idx,s)`

1. Check なら source 式そのものを `infer(...,Check)` で検査。
2. source を eval して `Neu(Proj(name,idx,sv),[])` を構築。
3. その neutral に `type_of` を適用し、前述の `proj_type` へ進む。

##### literal

Nat/String とも `literal_type` を通る。単に名前付き定数を返すのではなく、組込みの宣言型を `Sort(1)` と照合する。

#### 1.5 application spine と beta redex の最適化

application は head と引数を一気に集める。通常は 16 個まで stack 上の `MaybeUninit` 配列、それを超えるものだけ cold path で `SmallVec<[...;32]>` に集める。引数配列は外側から内側の順で積まれ、処理は逆順、すなわち本来の適用順である。`infer.rs:251-306,405-426`。

```text
infer_spine(f, outermost_to_innermost_args):
    if Check and f is Lam and args is nonempty:
        a = innermost/first argument
        ft = infer_redex(f.domain, f.body, a)
        rest = remaining outer args
    else:
        ft = infer(f,mode)
        rest = all args

    for a in application order(rest):
        p = ft if ft is Pi else whnf(ft)
        require p == Pi(d,c)
        if Check:
            at = infer(a,Check)
            require def_eq(at,d), otherwise "application type mismatch"
        x = eval(a) if closure may use binder else dummy
        ft = inst_pi(p,c,x)
    return ft
```

直接の `(fun x => b) a` では、lambda の型を作ってからすぐ Pi を instantiate する代わりに `infer_redex` を使う。

1. domain 注釈が Sort であることを確認して eval。
2. 引数の型を Check し、domain と `def_eq`。
3. body が binder を読みうるときだけ引数を eval。
4. canonical local `x` の下で body を一度だけ Check 推論して型 `T`。
5. binder を使うなら `zeta(x,a,T)`、使わないなら `T` をそのまま返す。

これは beta-redex ladder の各段で本体を何度も推論し直さないための中心的経路である。`infer.rs:159-186,269-283`。

未使用引数を表す `dummy` は `Sort(0)` の値で、実際に型へ現れることはない。may-use ビットは wide body では上近似でよい。`uses_arg=false` の場合だけ省略できることが必要で、細かな正確性より誤って「使う」と判断する分には安全性を損なわない。`src/value_checker/mod.rs:117-138`、`eval.rs:581-589`。

#### 1.6 推論 cache の正確な keyed 条件

cache の種類と採用条件は次の通り。`src/value_checker/tables.rs:76-133`、`infer.rs:206-248,333-379,499-563`。

| table | key | 追加で必要な条件 |
|---|---|---|
| `infer_closed[Check]` | `(expr,Sub)` | `Scoped.uparams` が現在の universe パラメータ集合に含まれる |
| `infer_open[Check]` | `(expr,Sub,env.key)` | 同上 |
| `infer_closed/open[Only]` | 同上 | Check へは流用しない |
| `infer_proj` | `(expr,Sub)` | 保存した環境と現在環境が expression の support 全てで pointer 一致、mode が適合、宇宙 scope も適合 |
| `insts` | `(Pi value pointer, argument value pointer)` | `typed=false` の codomain instantiate だけ |

`Scoped { ty, uparams }` の `uparams` は「その型を導く際に scope 内宇宙パラメータへ依存したか」の記録で、空ならどの宣言からでも使える。`Check` 中に `check_level` が Param を含む level を見ると `scoped` を増やし、式の入口の mark から増えていれば現在の `uparams` を記録する。Check cache hit で非空の依存を採用した時も `scoped` を増やし、外側が依存を見失わないようにする。`mod.rs:305-320`、`infer.rs:498-505,556-563`。

fast path は `uparams` が空か現在の列と同一という二つの cheap case だけ処理する。subset でもよい一般 case は slow path の `admit` が `within` で処理する。`within` の結果は最大 8 件だけ小さく cache する。`mod.rs:293-303`。

通常の open-expression cache では、`Lam/Pi/Let` に対して事前に `trim(env,e)` し、実際に読む de Bruijn slot だけを持つ正準環境にする。結果は trimmed key と元 raw key の両方に入れる。trim 後の hit を raw key にも昇格するため、二度目からは trim 自体を避けられる。

一方 `infer_proj` は application について key から環境を省き、保存時の環境と support 上だけ `agree` で一致させる。全環境が別オブジェクトでも不要な capture が違うだけなら hit する。hit した結果は通常の exact-environment cache にも写す。support を正確に求められないほど広い式では安全側に miss する。`infer.rs:349-379,526-553`、`eval.rs:687-749`。

これは eval 側の `eval_proj` と同じ戦略で、entry は direct-mapped・bounded・eviction ありの lossy cache である。衝突しても再計算になるだけで、正しさには影響しない。`tables.rs:410-573`。

### 2. 定義等価性 (`conv.rs`)

#### 2.1 外側：pointer、確定 cache、bounded structural equality

`def_eq(t,s) -> R<bool>` は「等しい」「等しくない」を bool で返し、入力不正や資源枯渇は `Stop` で抜ける。

```text
def_eq(t,s):
    if t and s are same pointer: true
    known = verdicts[unordered(pointer(t),pointer(s))]
    if known == true: true
    if known == false: false             # tick 済みの slow entry で返す

def_eq_slow(t,s):
    tick
    same = bounded_structural_same(t,s,fuel=512)  # false は「不明」
    stack guard
    result = same OR def_eq_core(t,s)
    if result OR (not deriving AND neither side is Lam):
        verdicts[t,s] = result
    return result
```

`verdicts` は address pair を小さい順に正規化するため、一つの probe・一つの entry で両方向を扱う。確定した不等も保存するが、lambda が関わる負の結果と、規則 derive 中の負の結果は保存しない。`conv.rs:64-101`、`tables.rs:656-714`。

`same` は hash-consed value を最大 512 ノード分だけ構造比較する高速フィルタである。Sort level や Const level はここでは pointer 同一性だけを見るため、`same=false` は非等価ではない。後段の `level_eq` が意味的な宇宙等価を見る。Nat/String は内容、neutral は head・全引数、Pi/Lam は domain・closure・環境を再帰比較する。closure の Lam lazy domain は force せず、式・代入・環境が同じかを見る。`conv.rs:104-168`。

environment は key が同じなら即 true、Node 同士なら head を比べながら tail へ進み、片方でも Frame 等なら両 iterator で比較する。これも同じ fuel を消費する。

#### 2.2 `quick` と binder の等価性

`quick` は pointer/cached-positive、Pi 同士・Lam 同士、binder の比較、Sort の `level_eq`、Nat/String の内容比較を返す。それ以外は `None` であり、後段へ進む。`conv.rs:171-182`。

Pi/Lam の共通 binder は loop で剥がす。`conv.rs:209-243`。

```text
def_eq_binding(t,s):
    save conversion depth
    while both sides remain Pi-Pi or Lam-Lam:
        if Lam-Lam and lazy domains are pointer-equal and closures identical:
            true
        force lazy lambda domains if needed
        compare domains by pointer, else def_eq; false => false
        if closures have same body/sub/typed and same env identity: true
        x = canonical_local(depth,right_domain)
                if either closure uses this binder else dummy
        depth += 1
        t = left_closure[x]
        s = right_closure[x]
    def_eq(t,s)
    restore depth even on error
```

canonical local は `(depth,key(domain))` で cache される。同じ depth・domain の sibling binder では local を共有して pointer/cache hit を増やし、nested binder は depth が違うので衝突しない。`binder_local` を呼ぶ側は depth を一つ増やし、`restoring_depth` が成功・失敗のどちらでも元に戻す。`conv.rs:184-207`。

#### 2.3 `def_eq_core` の正確な優先順位

次の順序は結果だけでなく、爆発的な reduction を避けるために重要である。`conv.rs:245-314`。

```text
def_eq_core(t,s):
  1. quick(t,s) が decision を持てば返す。
  2. stack guard。
  3. Bool.true shortcut:
       right が Bool.true の neutral で、left が closed で、
       whnf(left) も Bool.true なら true。
  4. 同じ Const head・同じ宇宙・同じ非空引数数なら、
     bounded same-head argument probe を試す。成功なら true。
  5. left が静的に proof でないと確実でなければ proof irrelevance。
     Some(result) なら返す。
  6. t,s を whnf_core。変化があれば quick を再試行。
  7. lazy_delta(t,s)。Ok(bool) なら decision、Err(stuck pair) なら続行。
  8. zero-argument Const 同士は name+levels、Proj 同士は
     structure name+index+source def_eq で true を返せる。
  9. もう一度 whnf_core。変化したら def_eq_core を再帰。
 10. 順に OR：
       def_eq_app
       function eta(t,s), function eta(s,t)
       structure eta(t,s), structure eta(s,t)
       partial-function eta
 11. String literal を String.ofList へ展開する比較。
 12. unit_like(t,s)。
```

ここでの `whnf_core` は iota/recursor、projection、let-local の head 簡約を行うが、定義の delta を全て展開する `whnf` ではない。delta は `lazy_delta` が管理する。`src/value_checker/whnf.rs:31-73`。

#### 2.4 proof irrelevance

基本規則は非常に短い。`conv.rs:352-359`。

```text
proof_irrel(t,s):
    tt = type_of(t)
    if !is_prop(tt): None       # t が proof であると確定しない
    st = type_of(s)
    Some(def_eq(tt,st))          # 同じ Prop の証明なら true、型が違えば false
```

つまり、**proof 項同士の中身は一切比較せず、型だけ比較する**。型が違うときの `Some(false)` は後続の reduction を待つ必要がない決定である。

この高価な型推論を避けるため、left value が明らかに proof でない場合はスキップする。`statically_not_proof` は次を proof でないと判定する。`conv.rs:317-350`。

- `Sort`、`Pi`、Nat/String literal。
- 部分適用を含む Const で、その残りの型が Sort（つまり型を作っている）。
- その値の型の head が、結果宇宙が構文的に必ず正の型である Const。
- 同様の判定ができる、引数なし Local。

`positive` は `Succ`、`Max` の少なくとも一方が positive、または `IMax(_,b)` の `b` が positive の場合だけ true。Param など不明な場合は false となり、proof_irrel を試す安全側に倒れる。`src/checker/env.rs:104-112`。この静的前置判定は近似なので再実装で省略しても意味論は保てるが、proof_irrel 自体は省略できない。

proof irrelevance は application の引数比較にも別の最適化として現れる。後述の `relevant` が、型が構文的に `Prop` の引数を比較対象から外す。

#### 2.5 same-head argument probe：適用規則・無引数化・budget

`f a₁ … aₙ` と `f b₁ … bₙ` が同じ定義可能な定数 head、同じ宇宙、同じ n（n>0）の場合、body を unfold せず `aᵢ ≡ bᵢ` を試す。これは congruence による近道であり、失敗しても不等ではない。`conv.rs:258-266`。

budget は `Hint::Regular` が 16384 steps、projection のように unfold が安い head を含むその他の hint が 1024 steps。`conv.rs:14-30`。

```text
probe_args(pair,budget):
    if speculative fail_cache contains pair: false
    if already inside an outer probe:
        return args_eq(pair)            # 入れ子の独立 budget を作らない

    outer = global steps_left
    budget = min(outer,budget)
    steps_left = budget
    probe_outer = Some(outer)
    r = args_eq(pair)                   # 実際の失敗と打ち切りを一時的に捕捉
    used = budget - steps_left
    steps_left = outer - used           # global budget から消費分だけ引く
    probe_outer = None

    if r is Err AND checker.fail is Some:
        propagate Err                  # reject/internal/global decline を隠さない
    if r is Err AND fail is None:
        treat as inconclusive false     # probe-local work exhaustion
    equal = r == Ok(true)
    if !equal: fail_cache[pair and reversed pair]
    return equal
```

重要なのは、probe 用 budget が 0 になった時の `tick_slow` が理由を記録しない素の `Stop` を返す点である。通常の work exhaustion は `Failure::Declined(Exhausted(Work))` となるので区別できる。`src/value_checker/mod.rs:240-273`。

##### `relevant`：比較しなくてよい引数の mask

愚直に全引数を比べるのではなく、`(constant name, argument count)` ごとに `Rc<[bool]>` の mask を作って cache する。`conv.rs:391-433`。

1. 初期値は全て `true`。
2. 定義本体があれば、最大 count 個の lambda を剥がす。残り body の support から、剥がした各引数が使われていないなら `false`。
3. body support が大きすぎて計算できなければ `true` を保つ。
4. 宣言型の Pi を引数順に歩き、まだ relevant な引数の domain が `prop_type` と分かれば `false` にする。

`prop_type` は構文的な判定であり、Const の宣言型や先行 binder の型を辿り、適用完了後が `Sort` で `zero(level)` になるかを見る。Pi 型は codomain 側を再帰的に見て、domain を `doms` に一時的に積む。`zero` は `Zero`、`Max(a,b)` の両方が zero、`IMax(_,b)` の `b` が zero を認識する。判定できなければ `false`（proof とは確定せず引数は比較する）なので、近似が等価性を広げることはない。`conv.rs:33-40,435-455`。

最後に `args_eq` は長さが同じことを確認し、mask が true の場所だけ `def_eq` する。`conv.rs:457-472`。

#### 2.6 lazy delta：どちらをどの順で unfold するか

delta は必要な側を一段ずつ展開し、そのたび `whnf_core` と `quick` を試す。`unfold_core(v)` は必ず `unfold(v,false)` を一段行い、hint があったのに展開できなければ internal error にする。`conv.rs:500-505`。

`lazy_delta` の一回の loop は次の通り。`conv.rs:507-563`。

```text
loop:
    (a) Nat.zero/succ offset を試す。
    (b) 両辺 closed なら left、次に right の primitive Nat 縮約を試す。
        縮約できた方と相手を def_eq_core して終了。
    (c) 両辺の delta_hint を取る。
    (d) 過去に展開した head と出会ったか met_past を調べる。
    (e) hint ペアで分岐：
        (None,None)  => 両辺を caller に stuck pair として返す
        (Some,None)  => left を一段 unfold
        (None,Some)  => right を一段 unfold
        (Some,Some)  => unfold_order に従う
    (f) quick(t,s)。
```

両辺の hint が同順位の Regular で、同じ Const head・宇宙・非空引数列なら、両方 unfold する前にもう一度 `probe_args` できる。成功すれば true、失敗なら**両側を一段ずつ**展開する。

##### `unfold_order`

`Ordering::Less` が left、Greater が right を展開する。`src/checker/env.rs:90-101`。

- Regular 同士：height の大きい方を先に展開し、同じなら同時（`b.cmp(a)` の結果を使うため）。
- `Abbrev`：最も進んで展開する側。
- `Opaque`：最も展開を遅らせる側。
- Opaque 同士・Abbrev 同士：同順位。
- 片側しか unfold できなければ、その側を展開する。

`Hint::Regular(n)` は通常 definition、`Opaque` は theorem、`Abbrev` は eager 側の定義である。実際の `Declar::unfoldable` は `Def` と `Thm` だけで、`Declar::Opaque`・axiom・constructor 等は展開しない。宇宙引数の個数が正しくない定数も delta できない。`src/term/decl.rs:99-113`、`src/value_checker/whnf.rs:133-205`。

##### `met_past`：非対称に展開した過去との合流

left/right の塔の高さが違う場合、片方を深く展開した後に反対側が過去の head と同じ形へ来ることがある。これを見逃すと不要な展開や循環に入る。

- 非対称に Regular head を展開する直前、その applied neutral を最大 4 個だけ保存する。
- 保存対象は `Head::Const` で引数が非空のものだけ。
- 以後の各 loop で、保存した側と反対側の現在値を調べ、同じ定数名・宇宙・引数数なら argument probe。
- 成功すれば、その過去形は他方へ reduction で戻れるので、等しいとして終了する。

正確な向きは `right=true` が「right を展開した記録」で、比較対象 `cur` は現在の left。同じアルゴリズムを順方向にも逆向きにも動かせるよう、保存した flag で反対側を選ぶ。`conv.rs:48-55,507-551,565-578`。`remember` は容量 4 を超えると追加しない単純な履歴で、ring buffer ではない。

#### 2.7 stuck neutral・literal・projection の比較

lazy delta 後も残る特別規則は以下の通り。

- **head equality**：Local は ID、Const は名前と `levels_eq`、Proj は structure 名・index・source の `def_eq`。`conv.rs:580-587`。
- **application**：両方 neutral、少なくとも一引数、引数長が同じ、head 等価。Const なら proof/未使用引数を除く `args_eq`、Local/Proj なら全引数を `def_eq`。`conv.rs:589-605`。
- **zero-arg neutral**：Const 同士は名前・宇宙、Proj 同士は structure 名・index・source が一致すれば true。名前の比較を省かない。`conv.rs:280-294`。
- **Nat offset**：両方 `0`（literal 0 または `Nat.zero`）なら true。両方に predecessor がある場合だけ predecessor 同士を `def_eq` する。positive literal `n` には `n-1`、1 引数の `Nat.succ a` には `a`。片方しか predecessor を取れなければ `None`。`conv.rs:474-498`。
- **String**：片方が literal、他方の head が `String.ofList` の場合、literal を Unicode scalar ごとの `Char.ofNat` と `List.cons` からなる `String.ofList` 値へ展開し、`def_eq_core` する。`conv.rs:656-675`、`whnf.rs:410-433`。

#### 2.8 eta 規則を一つずつ再現する

##### 関数 eta

`t` が Lam、`s` が Lam でない場合だけ `eta(t,s)` が動く。`conv.rs:607-628`。

1. `type_of(s)` を `whnf` して `Pi(d,_)` を得る。関数でなければこの heuristic は不適用。
2. `t` の lazy domain を force し、`d` と定義等価か確認。
3. canonical local `x:d` の下で、`a=t.body[x]`、`b=s x` を作る。
4. `def_eq(a,b)`。

逆方向は core が `eta(s,t)` でも試す。domain 不一致は eta 不適用として false であり、直ちに全体の不等を意味しない。

##### structure eta

`s` が eta 可能 structure の**完全適用された constructor**である時に `eta_struct(t,s)` が動く。`conv.rs:630-654`。

```text
require args.len == num_params + num_fields
require structure_like(constructor.induct)
require def_eq(type_of(t),type_of(s))
for each field i:
    require def_eq(Proj(I,i,t), constructor_args[num_params+i])
return true
```

パラメータは逐一直接比較せず、まず両辺の型が同じことを確認する。片方が任意の term `t`、もう片方が `C params (proj₁t) … (projₙt)` となる規則である。core が左右両方向に試す。

##### 部分適用 constructor / recursor の eta

`partial(v)` は次を検出する。`conv.rs:677-696`。

- eta 可能 structure の constructor で、`num_params+num_fields` より引数が少ない。
- recursor で、引数数が `major_idx` 以下、かつ K または eta 可能 structure の recursor。

`eta_partial(t,s)` は少なくとも片方が partial のとき、両辺の型が Pi で domain が等しいことを確認し、同じ fresh local を一つ両辺に適用して `def_eq` する。これを再帰的に繰り返すことで、必要な残り引数を与える。単なる Lam eta では、もともと Lam でない部分適用定数を比較できないため、この規則が必要である。`conv.rs:698-721`。

##### unit-like eta

関数が常に unit-like な値を返す場合や、eta structure の全 field が proof か unit-like なら、値は一つに決まる。`conv.rs:723-756`。

```text
unit_valued(v):
    ty = whnf(type_of(v))
    if ty = Pi(d,_):
        return unit_valued(v x) for canonical local x:d
    if ty = application of structure_like I:
        for every field i:
            p = Proj(I,i,v)
            if !is_prop(type_of(p)) AND !unit_valued(p): false
        return true
    otherwise false

unit_like(t,s):
    if !unit_valued(t): false
    return def_eq_core(type_of(t),type_of(s))
```

「両辺それぞれ unit_valued」とはせず、left が unit-like な型に住むことを確かめ、最後に両辺の型が同じことを確認する。field 検査では `is_prop(pt)` は `pt` の型が `Sort(0)` かを見る。再帰的な空データ構造と、そこへ至る関数をカバーする。

#### 2.9 unfold と conversion のその他の最適化

- `whnf` は `whnf_core → primitive Nat → delta` の loop で、通った全 path に memo を付ける。`lazy_delta` はその全自動 `whnf` ではなく `whnf_core` と一段 unfold を使う。`whnf.rs:31-131`。
- `unfold(v,rules)` の `--lazy_delta--` 指定は `rules=false`。hot definition の派生規則が複数段を飛ばすと same-head の中間状態を見失うので、lazy delta では発火させない。派生規則が発火した結果は `unfold` memo にも入れない。`whnf.rs:136-205`。
- 通常の `whnf` では、definition value を `(name,levels)` で cache し、32 回を目安に hot 化する。派生規則は bounded な探索で具体コンストラクタへの場合分けを作り、失敗した場合は探索ノード・枝を rollback し、理由を消して通常の definition 適用へ戻す。規則作成は最適化なので、derive 失敗を入力の reject にしてはいけない。`src/value_checker/derive.rs:1-109`、`whnf.rs:177-205`。
- 値ごとの `whnf_core/whnf/unfold/type` memo は checker epoch で区切る。同じ arena・pointer を使う accepted declaration 間で durable table を再利用しても、別 checker の per-value memo を読まない。`src/value_checker/value.rs:25-46`、`mod.rs:168-195`。
- `memocheck` feature では cache hit を監査用再計算と比較できる。これは検査アルゴリズムの結果を変える経路ではない。

### 3. 宣言検査 (`decl.rs`)

#### 3.1 通常宣言

`check(idx)` は `check_in` から抜けた `Stop` を、保存された `Failure` に変換する。最初に arena limit を見てから、宣言ごとの状態を次のように設定する。`decl.rs:13-46`。

```text
uparams = declaration.uparams
included.clear()
limit = idx                    # idx 自身と未来は見えない
```

各宣言の処理：

| declaration | 処理 |
|---|---|
| `Axiom(info)` | `check_type(info.ty)` のみ |
| `Def(info,value,_)` / `Opaque(info,value)` | `check_telescope(info.ty)` 後に `check_value(value,info.ty)` |
| `Thm(info,value)` | telescope の宇宙 `l` が **ちょうど 0**、`check_value` |
| `Ind/Ctor/Rec/Quot` | ここでは `unreachable!("bridged declaration")`、別の inductive/quot 経路 |

定理の命题条件は `l<=0` ではなく `level_eq(l,zero)` で、違反時は `"theorem type is not a proposition"`。definition の型は任意の well-formed Sort でよい。

#### 3.2 telescope 検査と cache 共有

`check_type` は empty env・identity substitution で `infer(...,Check)` し、`ensure_sort` で宇宙 level を返す。`decl.rs:48-52`。

`check_telescope` は次のいずれかなら通常の `check_type` に落とす。

- `!ty.closed()`。
- 先頭が Pi でない。
- `(ty,id)` の `infer_closed[Check]` が既にある。

それ以外は手動で先頭 Pi 列を歩く。`decl.rs:55-92`。

```text
env = empty; e = ty; sorts=[]
while e = Pi(domain_expr,body):
    tick
    s = infer(env,id,domain_expr,Check)
    sorts.push(ensure_sort(s))
    d = eval(env,id,domain_expr)
    x = binder_local(d); env.push(x)
    e = body
l = ensure_sort(infer(env,id,e,Check))
for s in reverse(sorts): l = imax(s,l)
insert infer_closed[Check][(ty,id)] = Sort(l), with universe dependency
return l
```

canonical local を使うので、続く value 検査が同じ domain と depth で binder を開いた際に、type 検査で温めた eval/infer cache を共有できる。手動結果を cache するときも、入口の `scoped` mark から依存が増えたかを見て `uparams` を記録する。

#### 3.3 value を宣言型と照合する手順

`check_value_in` は外側の `Lam` と宣言型の `Pi` を同時に剥がす特殊経路を持つ。`decl.rs:95-129`。

```text
env = empty
deferred_domain_checks=[]
while value=Lam(a,body) AND type=Pi(b,type_body):
    dom = eval(env,id,a)
    if a != b:
        infer(env,id,a,Check) and ensure_sort
        deferred_domain_checks.push(dom, saved_env=env, expected_expr=b)
    x = binder_local(dom)
    env = push(env,x)
    value = body; type = type_body

inferred = infer(env,id,value,Check)

for (dom,saved_env,b) in deferred_domain_checks (outer to inner):
    expected = eval(saved_env,id,b)
    require def_eq(dom,expected), otherwise declaration type mismatch

expected_result = eval(env,id,type)
require def_eq(inferred,expected_result), otherwise declaration type mismatch
```

lambda 注釈 `a` と Pi domain `b` が同じ syntax pointer なら、domain 自体の再検査も `def_eq` も省く。宣言型がすでに well-formed なので domain は妥当だからである。異なる注釈なら lambda 側の型を検査し、比較は expected domain を後で評価できるよう env ごと保存する。

本体の推論は lambda 側 domain の local 上で行われ、最後に expected result 型との比較を行う。Lam/Pi のどちらかが先に尽きても問題ない。残りを普通に `infer` して型を比べるため、部分的な lambda、余分な Pi、逆に不足する lambda も同じ最終比較で処理される。

#### 3.4 inductive/recursor の追加 obligation

`RecCheck` は 4 種類ある。`decl.rs:132-139`。

##### `Sort(ty)`

通常の `check_type(ty)`。

##### `Ctor(ty,np,bound)`

constructor telescope を順に開き、各 binder domain を `infer(Check)`・`ensure_sort` する。`k>=np`、すなわち structure パラメータを超えた field 型の宇宙 `l` に対して `leq(l,bound)` を要求する。失敗理由は `"constructor field universe exceeds inductive universe"`。最後の結果型も `infer(Check)` と `ensure_sort` で検査する。depth は検査終了時に復元する。`decl.rs:142-165`。

##### `Type(actual,want)`：recursor 型

`actual.same(want)` なら、検査済み specification から自分で構築した recursor と同じなので何もしない。異なれば、

1. actual を `check_type`。
2. actual/want を empty env で eval。
3. `def_eq` でなければ `"incorrect recursor type"`。

という二重確認になる。`decl.rs:174-184`。

##### `Rule(rhs,want)`：計算規則

`rhs.same(want)` なら信頼して通す。異なる場合は、

1. `want` と `rhs` の両方を `infer(Check)`。
2. 両者の型が定義等価であることを要求。
3. 両方を eval し、値も定義等価であることを要求。

型だけでなく reduction 後の値も比較する。どちらの失敗も `"incorrect recursor computation rule"`。`decl.rs:185-200`。

#### 3.5 `RecChecker` の batch・再利用・失敗 semantics

`RecChecker` は `Option<Vc>` を持ち、同じ inductive block の複数 obligation 間で value core・eval・cache を共有する。ただし前の `limit` より小さい limit が来たら破棄する。これは宣言可視性が後戻りする時に古い cache を使わないためである。`decl.rs:207-258`。

各 batch の開始時に、

- external `Ctx` と `swap`。
- identity universe substitution。
- 呼び出し側の残り `steps` を取り込む。
- 現在の `uparams`・`limit` を設定。
- `included.clear()`。

を行い、終了時に `Ctx` と残り steps を戻す。

結果は通常宣言と少し違う。

- 全て成功：`Ok(None)`、Vc を残して次の batch に備える。
- obligation i が `Rejected`：Vc を破棄して `Ok(Some(i))`。
- `Declined` または `Internal`：Vc を破棄して `Err(failure)`。

`Ok(Some(i))` を「inductive 全体の最終 reject」と解釈してはいけない。呼び出し側の term core が i 以降を再判定し、そこで実際に入力 reject を得る設計である。もし term core が全て受理したのに value core が reject したなら、checker の不一致として `Internal("the cores disagree on an inductive")` にする。`src/checker/native_inductive/recursor.rs:230-279`。

### 4. 誤り・資源・cache 寿命の扱い

#### 4.1 三種類の `Failure`

`src/term/outcome.rs:22-52` の分類：

- `Rejected(String)`：输入や定義等価性条件の違反。exit status は rejected。
- `Declined(Exhausted(budget))`：work・stack・arena 等の資源枯渇。
- `Declined(Unsupported(_))` または `Internal(String)`：未対応、実装不変条件違反を区別。

`reject!`/`ensure!` は `Failure` を直接返すのではなく、`vc.fail=Some(...)` して `Err(Stop)` で戻る。したがって `R<bool>` の `Ok(false)` は正常な判定であり、semantic error ではない。application mismatch や declaration mismatch は、呼び出し側の `ensure!(def_eq(...))` が初めて Rejected にする。

conversion に特有の内部エラーは、`delta_hint` が存在したのに `unfold` が `None` となった場合の `"delta hint without unfolding"` である。通常の stuck 定数（axiom、opaque など）は error ではなく `delta_hint=None` として構造比較へ進む。`conv.rs:500-505`。

`level_eq`・`levels_eq`・`leq` は underlying `Ctx` が `None`（未対応の宇宙形式）を返すと bool false にせず、`LEVEL_FORM` の理由で reject する。`src/value_checker/mod.rs:275-291`。

#### 4.2 stack・work・arena

- `infer_fast`、`type_of`、conversion、評価など再帰に入る前に `guard()` で現在 stack を確認。
- `tick()` は step を一つ消費。0 なら通常は `Declined(Work)`、ただし argument probe 等の内部 budget 中は理由を記録しない `Stop`。
- arena は全 step ではなく 1024 step ごとの stride と宣言入口で検査し、hot path の負担を減らす。
- `steps_left`、probe の外側 budget、現在まで使った arena の base は state の一部であり、投機 budget が global work を水増ししない。

`src/value_checker/mod.rs:175-195,209-273`。

#### 4.3 確定 cache と投機 cache を分ける

次の二つを同じ「否定 cache」として扱ってはいけない。

1. `verdicts`：**全ての規則を終えて確立した**等・不等。対称 key。通常 declaration 間でも durable。
2. `fail_cache`：same-head argument probe が false または probe-local exhaustion で、argument congruence をまた試すだけ無駄だと記録するもの。**不等の証明ではなく、後続の delta・eta を禁止しない**。双方向に登録し、declaration をまたぐ durable へは持ち越さない。

`src/value_checker/tables.rs:119-170,625-654,656-714`。この分離により、budget 不足で一度失敗した speculative probe によって真の等価式が負に cache されることはない。

同様に universe の inclusion 判定、support、Pi instantiate、lossy cache の衝突・ eviction は性能上の cache であり、miss を非等価や型エラーに結び付けない。

#### 4.4 checker 全体の生存期間

`Session` は宣言が受理された時だけ durable tables と Ctx を保存し、次のより大きい declaration index で resume する。失敗した checker の state は残さない。arena を reset・mutable にする場合も saved state を破棄する。`src/value_checker/session.rs:38-81,116-182`。

durable から外れる主要対象は budget-bound failure cache と lazy domain 等で、確定 verdict・型推論・eval・hash-consing 等は accepted declaration から先へ再利用される。値側 memo は epoch によって checker ごとに無効化される。再実装で生涯を単純化して全宣言ごとに cache を捨てることは可能だが、**失敗時に負の verdict や部分推論を正の cache として後へ流用することはできない**。

### 5. 再実装時の推奨構築順

1. `V/Head/Clo/Env`、de Bruijn lookup、beta instantiate、universe substitution、local ID を作る。
2. `type_of` と `infer(Check)` を cache なしで作り、application・Pi の `imax`・let・literal・projection を全て検査する。
3. `whnf_core`（recursor/projection/let-local）と一段 `unfold` を分ける。全部展開の `whnf` と混ぜない。
4. pointer equality → `quick` → `whnf_core` → `lazy_delta` → neutral/application → eta → literal → unit-like、という `def_eq_core` を作る。
5. proof irrelevance、projection の Prop 制限、structure/partial/unit eta を加える。これらは最適化ではなく受理意味論の一部である。
6. declaration checker、特に theorem の `Sort(0)`、constructor field の宇宙上限、recursor rule の型と値の双方を比較する部分を接続する。
7. その後に cache を戻す。最初は `verdicts` の positive と per-value memo に限定し、negative verdict・環境 trim・projected cache・same-head probe・hot rule derive は個別に加える。
8. same-head probe を入れる時は、専用 budget・global budget の消費引き継ぎ・失敗時の delta fallback・`fail_cache` を一組として実装する。
9. 最後に canonical local と cache 生存期間を導入する。local の再利用が変われば pointer-keyed cache の意味も変わるため、この順序を逆にしない。

#### 最小の確認用シナリオ

テスト実行はここでは行っていないが、再実装時には少なくとも次を区別して確認する必要がある。

- 同じ definition head で、未使用引数だけが異なるもの。
- same-head probe が途中で budget 切れになるが、両側 unfold すると等しいもの。
- 異なる高さの definition tower と、一度展開した頭へ反対側が後から到達する `met_past` のもの。
- Prop の二つの証明、および異なる Prop の証明。
- 完全 constructor と projections の structure eta、部分適用 constructor/recursor の eta。
- Prop な structure から data field、依存 field の取り出しを試す不正 projection。
- Nat let の body で値が必要な場合と不要な場合、Nat literal と succ 表現の混在。
- lambda 注釈が宣言 Pi domain と syntactic に同じ場合と、definitional には同じだが別 syntax の場合。
- `Scoped.uparams` が subset の宣言で正しく hit し、必要な Param を含まない宣言では再利用されない場合。

既存の対応材料は `src/value_checker/tests.rs:48-95` の term core との fixture 比較、`src/checker/tests.rs:163-198` の probe fallback、`239-285` の reduction order と projection rejection、さらに `src/checker/native_inductive/recursor.rs:230-279` の二コア照合である。

## `value_checker` の Session・lifetime・宣言間メモ化・メモリ管理・検証経路

> 対象は `reference/nano-lean`。以下の出典パスは同ディレクトリからの相対パス。value の内部表現、eval/whnf のアルゴリズム、表の全項目、derive 規則生成そのものは別報告に譲り、ここでは **Session をまたぐ所有権・安全性・切替・検証** に絞る。ソース調査のみで、テストは実行していない。

### 1. 三つの実装と実際の切替

#### 1.1 役割分担

| 実装 | 中心データと寿命 | 主な役割 |
|---|---|---|
| `kernel` | 所有する `syntax::Expr`、`Rc<Declaration>` を持つ `Environment`。宣言ごとに新しい内部 `Checker` | リファレンス実装。`nl-ref`、core 言語、export 検証、differential test の `reference`。通常は検査成功後にしか宣言を環境へ追加しない（`src/kernel.rs:41-115,187-229`）。 |
| `checker`（Term core / `Tc`） | import arena 上の interned `ExprPtr`。一つの `Tc` 内に型推論・WHNF・conversion 等の表を持つ | arena 上で直接項を扱う高速 core。通常宣言だけでなく、value core が受け持たない Quot/Ind/Ctor/Rec、arena fallback、reference kernel への adapter を担当する（`src/checker/mod.rs:125-149,172-198,279-380`）。 |
| `value_checker`（Value core / `Vc`） | interned value、closure/environment を Session arena に確保。durable tables を宣言間保持 | `nl-fast` の既定 core。評価値ベースの推論・変換・削減と、成功宣言をまたぐ cache 再利用を担当する（`src/value_checker/mod.rs:77-196`、`src/value_checker/session.rs:123-177`）。 |

`kernel` と `checker` は別物であるだけでなく、**Term core の一部から再び kernel が呼ばれる**。`Adapter` は `Store`、`kernel::export_validation::ExportSession`、項変換 cache を束ねる。`Tc::check_existing` は adapter 経由で依存宣言と対象を kernel へ渡し、work 残量も `Rc<Cell<u64>>` で双方向に引き継ぐ（`src/checker/inductive.rs:27-43,98-139,235-273`）。したがって「Value→Term fallback」と「Term→reference-kernel による既存宣言検証」は別の段階として再実装する必要がある。

#### 1.2 `Core` の入口と宣言種別による bridge

`Core::check` の分岐は次の通り（`src/checker/mod.rs:46-85`）。

```text
Core::Value -> Session::check(..., Some(adapter), native_only)
Core::Term  -> check_with_adapter(store, session.arena_mut(), ...)
```

`session.arena_mut()` を取ること自体が、後述する Value の保存状態を破棄する。Term core では成功時も Value の durable state を残さない。

Value core でも、最初に `bridged` が宣言種別を振り分ける（`src/value_checker/session.rs:16-33,123-143`）。

| 宣言 | Value core を選んだ場合の primary 実装 |
|---|---|
| `Axiom` / `Def` / `Opaque` / `Thm` | `Vc` |
| `Quot` / `Ind` / `Ctor` / `Rec` | `checker::check_shared`、すなわち Term core |

`Vc::check_in` の後者は `unreachable!("bridged declaration")` で、二重実装ではない（`src/value_checker/decl.rs:15-44`）。bridge 回数は `BRIDGED[quot, ind, ctor, rec]` の atomic counter で報告される（`src/value_checker/session.rs:16-26`、`src/fast.rs:407-414`）。

`CheckPath::Primary` と `CheckPath::Fallback` は**どちらの core が最終的に受理したか**を表す。単に bridge しただけでは Fallback ではない。Fallback は arena 枯渇後、`check_existing_only` で再検査できた場合にだけ返る（`src/checker/mod.rs:87-92,104-149`、`src/value_checker/session.rs:112-120`）。

`--term-core`、設定ファイルの `term_core`、CLI の `--fallback` は `Config` で最終設定に合成される。既定は `term_core=false`、`fallback=false` であり、既定の `native_only` は `!fallback = true` である（`src/fast.rs:38-56,91-110`、`src/bin/nl-fast.rs:69-78,126-151`）。つまり既定は Value core だが、上記種別の Term bridge は常に行われる。

### 2. Session の所有権と危険な lifetime

#### 2.1 二つの arena を区別する

```text
import 用 Arena（外部が所有）
  └─ Store<'a> 内の Name/Level/Expr など
                    ↑ &'a Store<'a>
               Session<'a>
                  ├─ state: Option<State>  ─┐
                  ├─ spare: Option<Spare>   │ store と Session arena の参照を含む
                  └─ arena: Box<Arena>  <───┘
```

- `Store` 側の arena は Session が所有せず、`&'a Store<'a>` が内部参照まで含めて寿命を固定する。
- 評価値・一時的に intern した項・`Ctx` の DAG は Session が所有する別の `Arena` に入る。
- `Box<Arena>` により Session 値をムーブしても `Arena` 本体のアドレスは変わらない。`State.ctx` は `&Arena` 自体も保持するため、アドレス安定性が重要である。
- コメントが明示する通り、struct field は宣言順に drop されるので **`state` を `arena` より先に宣言して先に破棄する**（`src/value_checker/session.rs:37-44,78-85`）。この順序を再実装で逆にしてはいけない。

出典: `src/term/arena.rs:8-18,32-51`、`src/term/ctx.rs:9-34`、`src/value_checker/session.rs:37-44,78-96`。

#### 2.2 `State` に残すもの・残さないもの

```rust
struct State {
    epoch: u64,                 // Session arena の世代
    last: u32,                  // 最後に成功した Value 宣言
    memo: u32,                  // Val 上メモの世代
    next_local: u32,            // 単調増加する local ID
    ctx: Ctx<'static, 'static>, // 実際の寿命を消去
    t: Tables<'static>,         // 同上、durable 部分だけ
}
```

保存対象はこの六つだけで、現在宣言の `uparams`、`limit`、work 残量、probe/derivation の途中状態、失敗などは保存しない。新しい `Vc::new` が work・stack guard・declaration scope を初期化し、その後で保存対象だけを戻す（`src/value_checker/session.rs:40-74`、`src/value_checker/mod.rs:121-159`）。これは「checker 全体を使い回す」のではなく、**純粋に再利用可能な内部状態だけを移す設計**である。

成功時の `suspend` は順序が重要である（`src/value_checker/session.rs:48-62`）。

1. 同じ Store/Arena を指す fresh `Ctx` を作り、`replace` で古い `Ctx` を `Vc` から取り出す。
2. `Tables::durable()` で永続可能な表だけを取り出す。
3. arena epoch、宣言 index、`next_local`、value memo epoch と一緒に `State` へ入れる。
4. `transmute` で `'static` へ消去する。安全性は型ではなく、後述の epoch 検査と Session の操作手順が担う。

`durable()` は全表を `d` へ移したあと、`fail_cache` と `lazies` だけを新しい `Vc` 側へ swap して戻す。したがって budget に左右される失敗 cache と lazy 一時値は durable state に残らず、成功後に `Vc` が drop される際に空にされる。その他の表は、「以前の宣言だけを読む」「単調増加する宣言へだけ進む」「失敗・fallback では破棄する」「型は依存した universe parameter を持つ」という条件で保持される（`src/value_checker/tables.rs:143-180`）。表項目を追加するときは `swap_scoped` と `recycle_below` の exhaustive destructure を両方更新し、**宣言限定か durable か、かつ recycle 時にどう空にするか**を必ず分類する。

#### 2.3 resume 時の検査と単調性

再利用は無条件ではない（`src/value_checker/session.rs:67-74,143-153`）。

```text
saved = state.take()
        .filter(s => s.last < idx && s.next_local < 2^31)
vc = Vc::new(store, &arena, limits)
if saved あり:
    assert(saved.epoch == arena.epoch(), "state outlived its arena")
    Tables<'static> -> Tables<'t>
    Ctx<'static,'static> -> Ctx<'t,'a>
    vc.next_local = saved.next_local
    vc.epoch      = saved.memo
else if spare あり:
    空の表を revive して使う（cache 自体は復活しない）
```

`last < idx` は cache の安全性そのものである。Store には未来の宣言も全て入っているが、`Vc::declar` と `Tc::declar` は `name.decl_idx() < limit` でしか名前解決できず、検査中の `limit=idx` にする（`src/value_checker/mod.rs:349-363,334-347`、`src/checker/mod.rs:640-654,345-354`）。以前の宣言の結果をより後ろの宣言で使うのは安全でも、同じ宣言や過去の宣言へ戻れば「未来を見た型・展開」を再利用しかねない。条件を満たさない State は drop され、新しい `Vc` を使う。

`next_local < 1<<31` も見た目以上に重要である。local は生成時に `checked_add` した単調 ID を持ち、interning key や open cache がその一意性を利用する。同一の永続表の中で ID を 0 に巻き戻さないため、wrap するかなり前に durable state を捨てて 0 から始め直す（`src/value_checker/session.rs:34-35,143-145`、`src/value_checker/mod.rs:298-309,335-352`）。

中間に bridged 宣言があっても、その成功時(stateはそのままなので `last` は古いまま)後の Value 宣言で再利用できる。古い cache は当時の `last` より前だけに依存し、新しい `idx` はさらに後ろなので、この飛び越しは安全である。逆に `Core::Term` 経路は `arena_mut()` が State を recycle するため、同じ保持は起きない。

#### 2.4 「epoch」は三種類ある

| 世代 | 更新・再利用 | 防ぐもの |
|---|---|---|
| `term::arena::EPOCHS: AtomicU64` | `Arena::default` と `Arena::reset` が global counter を `fetch_add`。各 arena/reset で一意とする（`src/term/arena.rs:8-29,61-76`） | reset 前の `'static` 化した State を新しい arena 世代で resume すること。 |
| `value_checker::EPOCH: AtomicU32` | `Vc::new` が `checked_add` する `fetch_update` で新世代を取得、枯渇時は `expect("value memo epochs exhausted")`。resume 時は `State.memo` で上書き（`src/value_checker/mod.rs:48,143-151`、`src/value_checker/session.rs:71-73`） | arena がまだ生きていても、別の `Vc` の `Val.memo` を読むこと。 |
| `Lossy` 表ごとの `epoch: u32` | `empty` で wrapping increment。古い stamp の slot は読まず、0 への wrap では slot を全て None にする（`src/value_checker/tables.rs:469-485,513-522,571-582`） | 大きい direct-mapped 表を物理的に全走査せず論理的に空にする際の stale hit。 |

`Val.memo` には `whnf_core`、`whnf`、`unfold`、`ty` がある。読み出しは `memo.epoch == vc.epoch` のものだけを認め、別世代の値に書き込む時は `Memo::reset` で全 slot を消す（`src/value_checker/value.rs:8-38`、`src/value_checker/mod.rs:161-190`）。Session resume では `State.memo` を戻すので、成功宣言間では value-local memo も世代が変わらず有効である。一方、新しい `Vc` に切り替われば、arena 上の古い `Val` がまだ残っていても stale memo にはならない。

なお arena の uniqueness は u64 wrap を明示検査していない。実用上の世代数を前提とした設計であり、value memo epoch は 32 bit wrap を panic で拒否し、Lossy は wrap を処理する、という違いまで再現するなら別々に扱う必要がある。

#### 2.5 reset・recycle・drop の安全手順

`Session::arena_mut` は単なる getter ではない（`src/value_checker/session.rs:97-109`）。

1. `state.take()` で全ての参照を含む State を Session から外す。
2. `s.t.recycle_below(usize::MAX)` で全表を空にし、空の capacity だけを `spare` に保存する。
3. その後で初めて `&mut Arena` を返す。

`Session::reset` はこの getter を経由してから `Arena::reset` するため、safe API 経路では「生きた State の arena だけ reset」が起きない。`State::resume` の assert はこの手順が破られた場合の最終防衛線である。

`Spare(Tables<'static>)` は cache を含む State とは別物で、**全 entry を空にした表の入れ物**である。`recycle_below` は全表を空にしたことを exhaustive destructure で確認してから `'static` へ変換し、`revive` は任意の arena lifetime へ戻す（`src/value_checker/tables.rs:192-279`）。したがって reset 後に別世代の値への参照を残さない。

もう一つの再利用先は `Vc::Drop` の thread-local `POOL: RefCell<Option<Spare>>` である。成功時は durable table が State に移った残りだけ、失敗時は `Vc` の表全体を空にしてスレッドごとの一枠に返す（`src/value_checker/mod.rs:109-118,137-141`、`src/value_checker/tables.rs:742-745`）。worker 間で貸し借りする global pool ではない。

### 3. `Session::check` の全手順と失敗分岐

再実装用に、実コードの順序を保った疑似コードを示す（`src/value_checker/session.rs:112-177`）。

```text
check(idx, limits, adapter, native_only):
  store = self.store

  if declaration[idx] is Quot/Ind/Ctor/Rec:
      (r, remaining_steps) = Term.check_shared(same Session arena, idx, limits, adapter)
      if r == ArenaExhausted AND NOT (native_only OR store.flagged):
          return recheck(idx, limits with steps=remaining_steps, adapter)
      if r is Err:
          self.state = None
      return r.map(Primary)

  saved = self.state.take()
                  .filter(last < idx AND next_local < 2^31)
  vc = Vc::new(store, same Session arena, limits)
  if saved exists: saved.resume(vc, arena)  // epoch assert を含む
  else if self.spare exists: vc absorbs empty revived tables

  result = vc.check(idx)
  [vstats: 宣言別報告と global 集計は成功・失敗の前に行う]

  if result is Ok:
      self.state = suspend(vc, arena.epoch, last=idx)
      return Ok(Primary)

  rest = limits with steps=vc.steps_left
  drop(vc)                                  // reset/fallback 前に全参照を消す
  if result == ArenaExhausted AND NOT (native_only OR store.flagged):
      return recheck(idx, rest, adapter)
  return result.map(Primary)

recheck(...):
  self.reset()                              // state/spare 処理 → arena reset
  Term.check_existing_only(store, arena, idx, rest, adapter)
  成功なら Ok(Fallback)
```

重要な失敗規則は以下の通り。

| 結果 | Term side の既存宣言・arena fallback | durable state |
|---|---|---|
| 受理 | 不要 | 通常 Value 宣言では保存。bridge 成功は以前の State を温存。 |
| `Rejected` / `Internal` | しない | 破棄。後に `nl-fast` が Session を reset する。 |
| `Work` / `Stack` / その他の decline | しない | 破棄。 |
| `Budget::Arena` で `!native_only && !store.flagged` | **残り steps で** `check_existing_only` | 再利用しない。reset 後は `state=None`。 |
| `Budget::Arena` で `native_only` または `store.flagged` | しない | 破棄して元のエラー。 |

ここでの fallback は `checker` 側の入口から `Tc::check_existing` を呼ぶが、通常の型・定理本体の検査はその内部で Adapter 経由の `kernel::validate_export_dependencies` に進む。adapter が無ければ変換した依存と対象から新しい `Environment` を作り、同じ kernel 検査を行う（`src/checker/inductive.rs:98-149`）。したがって Value で通常の推論をやり直す経路でも、単なる Term 再実行でもない。

`store.flagged` は format 3.2.0 の inductive flags を一つでも持つ場合で、reference kernel はその flags を尊重できないため無制限な reference fallback を禁じる（`src/term/intern.rs:348-360`、`src/import/importer.rs:961-967`）。

fallback は新しい全 work budget を与えない。`steps_left` を引き継ぎ、対象本体を再検査する。これは `fallback_cannot_accept_an_invalid_body_or_restore_an_exhausted_budget` と `arena_fallback_rechecks_the_target_body_and_reports_its_use` で直接固定されている（`src/checker/tests.rs:396-463`）。

### 4. メモリ閾値と並列 worker との接続

#### 4.1 閾値は四系統ある

| 設定・定数 | 既定 | 対象 |
|---|---:|---|
| `Limits::default().steps / arena_bytes` | 100,000,000 steps / 256 MiB | library/test での一宣言（`src/checker/mod.rs:30-47`）。 |
| `nl-fast` の `steps / arena_mib` | 200,000,000 steps / 4096 MiB | worker の一宣言（`src/fast.rs:24-27,104-110`）。 |
| `session_mib` | 64 MiB | 宣言終了後に Session arena を reset するか。`used_bytes` ではなく `allocated_bytes` と比較（`src/fast.rs:34,174-180,339-351`）。 |
| `table_bits` | CLI/config では 10..=16 | 各 Lossy 表の最大 2^N slots。次の growth から有効（`src/fast.rs:35-36,79-85,207-210`、`src/value_checker/tables.rs:491-502,552-560`）。 |

`Vc` は生成時の `base = arena.used_bytes()` を持ち、`used() = 現在の used_bytes - base` で **その Value 宣言が新たに使った分**を `arena_bytes` と比較する。宣言先頭と、tick により約 1024 steps ごとに検査する（`src/value_checker/mod.rs:140-147,193-195,224-267`、`src/value_checker/decl.rs:19-21`）。一方 `Tc::check_in` / `Tc::tick` は現在の `arena.used_bytes()` を直接見るため、暖めた arena の既存使用量も budget に入る（`src/checker/mod.rs:345-348`、`src/checker/defeq.rs:37-64`）。

この違いにより、`src/fast.rs:145-149` の「暖かい Session が宣言を飢えさせる」という説明は、そのままでは Term core と Value core から bridge された Term 検査に特に関係する。通常の `Vc` では以前の Value 宣言の arena 使用量を `base` が除外する。再実装時に両 core を同じ計算法にしてしまうと、accepted/declined と warm retry の発生が変わる。

`used_bytes` は `allocated_bytes - 現在 chunk capacity` で、未使用の chunk 末尾を除く。`allocated_bytes` には BigUint の推定量も入る（`src/term/arena.rs:36-59`）。`session_mib` には大きな chunk の予約分も効く一方、各 HashTable の heap 使用量は arena の `allocated_bytes` には含まれない。表の容量を見るには、`vstats` が別に集計する table footprint を使う。

`Arena::reset` は epoch を更新し、BigUint 用 Box を全て drop する。Bump の確保量が 16 MiB を超えていれば新しい `Bump` に作り替え、以下なら `Bump::reset` で chunk を再利用する（`src/term/arena.rs:10,65-76`）。さらに Session の `spare` と thread-local `POOL` は空の表の capacity を保持できるので、**arena reset ≠ 全メモリを OS/allocator へ返す**である。

#### 4.2 worker 内の再試行と reset の正確な順序

各 worker は `Session` と `Adapter` を一つずつ作り、隣接する declaration index を動的な小さめの連続区間で claim する。隣接宣言が同じ定数を使い cache が温まることを期待し、残りが減ると chunk も縮む（`src/fast.rs:212-224,267-284`）。再実装上、表の共有ではなく **作業分割で局所性を作る**点が重要である。

一宣言の外側の処理は次の通り（`src/fast.rs:294-356`）。

```text
warm = session.arena.used_bytes() > limits.arena_bytes / 16
r = selected_core.check(...)

if warm AND r == ArenaExhausted:
    session.reset()
    r = selected_core.check(... full limits ...)  // 同じ core の一度きりの救済

if r が Ok(Fallback): fallback counter++

if selected_core == Term OR r.is_err()
   OR session.arena.allocated_bytes() > session_bytes:
       session.reset()
```

したがって二種類の再試行を混同してはいけない。

1. **warm rescue**: Arena exhaustion のみ。`--fallback` がなくても動く。同じ `Core` を reset 後に再実行し、work budget は新しい `limits`。retry は一回。
2. **core fallback**: `!native_only && !store.flagged` の時だけ。Value/Term primary が残した steps で `check_existing_only` を使い、成功時 `CheckPath::Fallback`。

Term core は毎宣言後に reset されるので、実質的に Value の durable cache 継続は Value core 選択時だけである。Value core でも失敗時と arena 閾値超過時は reset する。

worker スタックは 256 MiB に設定され、`Vc`/`Tc` は `stack_floor` と 1 MiB（stack の半分がそれより小さい場合はそちら）の red zone で `Budget::Stack` に落とす（`src/fast.rs:29,268-271`、`src/resource.rs:4-45`）。深さを理由に OS の stack overflow へ落とさない設計である。

#### 4.3 並列化と shared state の境界

- 不変の `Store` だけを worker が共有し、Session arena、Value tables、`Adapter`、reference `ExportSession` は worker ごと。
- `Vc` の予備表 pool は thread-local。worker 間の cache 共有・lock はない。
- value memo epoch と arena epoch、bridge/reset counter は atomic。`vstats::TOTAL` だけ `Mutex` で宣言ごとの統計を加算する（`src/value_checker/session.rs:154-162`、`src/value_checker/stats.rs:133-143`）。
- `cap_tables` は worker 作成前に一度設定する global atomic である。既存表を即時縮小するのではなく、各表の次回 growth で制限する。
- 出力の declaration `indices` は `store.declars` を昇順に走って作られ、`dedup` 後も昇順。reorder 自体も Store をシングルスレッドで先に行い、各宣言を dependency の後ろへ保つ（`src/bin/nl-fast.rs:249-295`）。よって通常実行では State の「厳密に後の宣言だけ」条件を保ちやすい。外部から非単調順で呼んでも、条件を満たさなければ cache を捨てる。
- reference adapter の `ExportSession` も同様に、`target <= previous` または known dependency が 8192 を超えたら全 reset する。依存は `dependency_index < target` かつ未登録でのみ追加し、対象検査の失敗時も全 reset する（`src/kernel/export_validation.rs:5,107-165`）。Value State と独立に、「以前に受理した依存だけを使う」不変条件を持つ。

### 5. feature の意味と検証上の差

`Cargo.toml` には default feature はなく、`profile`、`vstats`、`derivecheck`、`memocheck` が独立に定義されている（`Cargo.toml:8-13`）。

| feature | 実質的な役割 | 通常検査との差 |
|---|---|---|
| `profile` | reference/export の区間計時などを有効化 | 判定oracleではない。 |
| `vstats` | value 操作の counter、arena/表の footprint、宣言別/top unfold 報告、native/legacy inductive 時間 | `NL_VSTATS` がないと `report` と宣言別詳細は出力しない。global 集計自体は有効（`src/value_checker/stats.rs:133-209`、`src/value_checker/session.rs:154-162`）。 |
| `derivecheck` | 最適化した derived reduction rule を通常評価と比較 | 不一致を assertion failure にする。Value core の derived rule 発火経路だけ。 |
| `memocheck` | Term/Value/shared `Ctx` の memo hit を再計算 | 一致を検査する診断用 assertion。再計算が停止した場合は結論を出さない。 |

#### 5.1 `derivecheck`

derived rule `fire` が `Some(r)` を返した時だけ、普通の delta body `f` を同じ引数へ `apply(f,args)` した結果 `u` も作る（`src/value_checker/whnf.rs:198-227`）。

```text
r = fire(derived_rule, args)?
u = apply(original_body_value, args)?
assert(self.deriving OR def_eq(r,u)?, "derived rule for {n} disagrees")
return r
```

- rule が発火しなかった場合は通常 `apply` だけで、比較対象はない。
- `deriving` の最中も `u` は計算するが、assert の右辺は短絡され、definitional equality の検査を再帰しない。
- 不一致や `?` の扱いは verdict への `Rejected` 返却ではない。不一致は panic、評価・def_eq の停止はその `R` のエラーとして伝播する。
- 追加の通常評価と def_eq を行うので、実行時間・arena・再計算系の到達性は通常 build と異なる。集計/速度比較をそのまま通常 build に外挿しない。

#### 5.2 `memocheck` の共通手順

Term と Value の `Audit` はほぼ同じだが、退避する probe/scope 状態が異なる（`src/checker/memocheck.rs:5-42`、`src/value_checker/memocheck.rs:5-50`）。

```text
if audit.active: return                    // 二重 audit を止め、nested memo hit は信頼
saved budgets/probe/failure [Value は scoped も]
steps_left = limits.steps                  // audit 自体は full work budget
audit.active = true
r = recompute()
audit = default()
saved state を復帰
assert(r != Ok(false), "memocheck: ... hit disagrees")
```

結果の比較は、Term では `ExprPtr` 同一または `def_eq`、Value では `ptr::eq` または `def_eq`。term/value 共に cache hit と同じ pointer である必要はなく、定義上同値ならよい。`Err(Stop)` は元コメントの通り「何も証明しない」ので assert せず、元の hit を使う。元の work/probe/failure は復帰する一方、再計算で増えた arena や実時間は元に戻らない。

`bypass` は「今検査している lookup 一段だけ miss にする」仕組みである。再計算本体に入ったら `audit_entered` 等で解除し、本体より下の cache は通常どおり使う。全 cache を再帰的に無効化する全再計算ではない。これが再帰爆発を防ぐと同時に、検査は「この hit は、他の正しい hit を前提に再現できるか」という帰納的な oracle になる。

主な接続点は以下の通り。

- **Term core**: 型推論、contextual な open type、正の equality cache、`whnf_core`、`whnf`、unfold（`src/checker/mod.rs:478-511`、`src/checker/contextual.rs:74-95`、`src/checker/defeq.rs:22-35`、`src/checker/whnf.rs:12-34,143-165,186-199`）。
- **Value core**: evaluation、公開 `infer` の戻り値、Pi codomain instantiation、正負の conversion verdict、`whnf_core`、`whnf`、Optional な unfold（`src/value_checker/eval.rs:96-137`、`src/value_checker/infer.rs:190-203,302-324`、`src/value_checker/conv.rs:64-96`、`src/value_checker/whnf.rs:24-55,77-116,123-161`）。
- Value の `infer` は hit 時だけでなく、`infer_fast` から返った結果を `infer_slow(env,sub,e,mode)` の bypass 再計算と比較する構造である。
- **共有 `Ctx`**: universe level の simplify・代入と単一 closed replacement の instantiation では、full-budget audit ではなく純粋な再計算と pointer/結果の完全一致を assert する（`src/term/ops.rs:24-39,296-321,399-418`）。Value/Term のどちらが呼んでも検査できる。

Term の `fail_cache` は「引数の投機的 probe が失敗・枯渇した」ことを表し、意味論的な不等号ではない。hit は投機だけを省き、その後の delta/eta 等は続くため、正負の equality を直接 oracle する Value verdict とは別物である（`src/checker/defeq.rs:66-95`）。

### 6. テストと CI が実際に保証するもの

#### 6.1 Value core / Session のテスト

| テスト | 内容と限界 |
|---|---|
| `src/value_checker/tests.rs:40-108` `fixture_outcomes_match_the_term_checker` | 30 fixture の各宣言について、(a) fresh arena の Term core、(b) fresh arena の Value one-shot helper、(c) 全宣言を通す `Session` を比較。Value の `Internal` は個別に fail。比較は `Failure::status` と成功 `CheckPath` であり、エラー文の完全一致ではない。`native_only=true` なのでこの比較自体は Term fallback を無効化している。 |
| 同 `:111-134` `nat_let_value_is_not_folded_in_its_body` | let 本体で Nat let 値を畳まない regression を Term/Value 両方が受理することを確認。one-shot であり Session reuse のテストではない。 |
| 同 `:136-185` `deep_term_declines_instead_of_overflowing` | 深さ 200,000 の application を 4 MiB stack で検査し、panic/overflow ではなく `Budget::Stack` を期待する。 |
| `tests/verdicts.rs:82-102` `persistent_sessions_match_fresh_ones` | 全 fixture/core について `Core::Term` と `Core::Value` で fresh な per-declaration verdict 列と persistent Session の verdict 列を比較。`verdict::each` は失敗後も続け、失敗時は reset するので、production の error/reset も含む（`src/verdict.rs:88-146`）。 |
| `src/checker/tests.rs:98-115` `a_reused_checker_cannot_reuse_types_or_unfoldings_from_a_later_scope` | Term core で未来 index を使って温めた cache を持ったまま昔の宣言を検査し、`check` 先頭の per-declaration cache clear で未知定数を引かないことを確認。Value State の `last < idx` と対になる safety test。 |
| `src/checker/tests.rs:396-463` の二つの fallback test | fallback が不正本体を受理しない、work を復活させない、Arena exhaustion 後に対象本体を再検査する、成功時 `CheckPath::Fallback` を返すことを確認。 |

`fixture_outcomes_match...` に含まれる `session-universe-scope`、`session-universe-subset`、`valid-deep-sparse-scope` は、universe parameter 付き cache を Session 継続で試す fixture である。durable な `infer_closed/open` は `Scoped { ty, uparams }` を持ち、Check mode で保存時に実際に scope へ依存した場合だけ現在の parameter list を記録する（Only mode と非依存の結果は空）。再利用時は、空・完全一致を inline の高速経路とし、それ以外も `admit` → `within` で **保存した各 parameter が現在の list に全て含まれる subset なら** 認める。list 外の parameter を使う hit は拒否し、依存する hit の利用では `scoped` を進めて後続 cache の scope 記録へ伝える（`src/value_checker/tables.rs:89-101,114-116`、`src/value_checker/mod.rs:319-332`、`src/value_checker/infer.rs:205-245,493-518,552-565`）。

#### 6.2 三者 differential と verdict の解釈

`verdict::check` は同じ入力を `check_export`（reference）、Term（`fast`）、Value（`value`）で走らせる（`src/verdict.rs:72-85,151-158`）。

- `checkers_agree_with_golden_verdicts` は fixture 全体の三者結果を golden `.verdict` と比較する（`tests/verdicts.rs:35-59`）。
- `every_rejection_is_shared` は core script の宣言を一つずつ足し、invalid declaration は reference accepted でないものを環境から除きながら全 prefix の一致を調べる（同 `:62-79`）。
- `Verdicts::agree` は Internal がないことに加え、「Accepted と Rejected が混在しない」ことを要求する。Unsupported と Accepted/Rejected の差だけでは disagreement にしない（`src/verdict.rs:56-68`）。一方 golden 比較は通常どおり文字列の差を検出するので、fixture の期待更新には差が現れる。
- mutation campaign もこの三者比較を利用し、外部 oracle 付き CI では更に公式 Lean kernel と比較する（`.github/workflows/ci.yml:31-41,72-82`）。

#### 6.3 arena・表・adapter の細部テスト

- `src/term/arena.rs:89-106`: BigUint への参照が Vec 拡張で動かないこと、reset で BigUint を回収すること、17 MiB 確保後の reset が chunk を保持しすぎないこと。
- `src/value_checker/tables.rs:866-901`: equality verdict の正反対称 lookup と empty、`table_bits` が Lossy 容量を制限すること。
- `src/kernel/export_validation.rs:188-231`: cached dependencies が export の展開順を保つこと、逆方向 target で Session を reset すること、Opaque を後続でも unfoldable にしないこと。
- `tests/cli.rs:179-197`: `nl-fast` の全宣言/2 threads/`--table-bits 10`/単一 Rec 指定が成功し、rec 選択で inductive block が bridge 経由になること。
- `tests/cli.rs:239-248`: `table_bits=9` が設定エラー exit code 2 になること。

#### 6.4 feature 付き CI は「専用テスト」ではなく既存 suite の再検査

`.github/workflows/ci.yml:17-34` の流れは次の通り。

```text
通常: cargo clippy --locked --all-targets -- -D warnings
      cargo test --locked --all-targets
      cargo test --locked --doc

differential:
      cargo test --release --locked --test verdicts --test mutate --test cli
      cargo test --release --locked --features derivecheck --test verdicts --test mutate
      cargo clippy --locked --all-targets --features memocheck -- -D warnings
      cargo test --release --locked --features memocheck --all-targets
```

つまり derivecheck は verdict/mutation の中で derived rule と通常評価が衝突しないかを試し、memocheck は unit・integration・persistent-session・mutation を含む全 target で cache hit oracle を働かせる。`derivecheck` や `memocheck` という名前の独立 unit test はなく、検査自体は上記の `#[cfg(feature = ...)]` assertion が担う。`vstats` は CI のこの箇所ではなく benchmark から値を回収する（`benches/kernel.rs:166-192`）。

直接の `Session` テストは多くが end-to-end であり、`State::resume` の epoch assert を故意に発火させる、`arena_mut` の直後に resume する、`LOCAL_RESTART` を強制的に超える、warm rescue を一度だけ呼ぶ、という専用の境界テストは現状見当たらない。安全上重要なこれらの条件は、再実装では API を safe に保つ不変条件としてコードで保証し、差分確認には persistent/fresh 比較だけでなく状態遷移の縮小テストを用意するのが扱いやすい。

### 7. 再実装時の不変条件チェックリスト

1. **Store の借用と評価 arena の所有を分離**し、評価 arena はアドレス安定な Box に置く。
2. **State → arena の順に drop**し、外部へ `&mut Arena` を渡す全経路で、先に State の参照を空にする。
3. `'static` 化した State は **同じ arena epoch・より後の宣言・local ID が restart 閾値未満**の時だけ resume する。epoch assert を省かない。
4. durable cache と declaration-local cache を表ごとに分類する。少なくとも budget-dependent failure と lazy は残さず、universe scope は値に添える。
5. 成功時だけ State を作る。通常失敗・bridge 失敗・fallback では再利用せず、fallback/reset 前に `Vc` を drop する。
6. arena reset とは別に **value memo generation** を設け、同一 arena 内で新しい checker を使った場合も古い `Val.memo` を読まない。
7. 予備表の `'static` 化は **全 cache key/value を空にした後**に限り、exhaustive な cleanup で新規表の見落としを防ぐ。
8. `last < idx` と `limit=idx` を組にする。片方だけでは「未来宣言を見た cache」や「未来定数の直接参照」を防げない。
9. primary の Arena exhaustion だけを core fallback とし、Rejected/Work/Stack は再試行しない。fallback は残り steps、warm rescue は full limits、という違いを保つ。
10. Term の絶対 arena 使用量と Value の per-declaration baseline を混ぜず、`used_bytes` / `allocated_bytes` / table heap / Lossy slot cap の閾値も分ける。
11. worker が共有するのは不変 Store と atomic 統計だけにし、Session・Adapter・予備表 pool の参照を跨がせない。
12. 検証 feature は受理判定の置き換えではなく、**再計算して同値性を assert する oracle** として独立に切替可能にする。`Err(Stop)` を不一致扱いしない、outer budget を復帰する、一段だけ bypass する、という有限性のための規則も一緒に実装する。

## `src/checker/**` 実装調査：term core・unbound 参照検査・native inductive

> 対象は `reference/nano-lean` の現行ソース。以下のパスは `reference/nano-lean/` からの相対パス。`src/kernel/**` 内部の証明検査アルゴリズム自体は別報告に譲り、ここでは `src/checker/**` からの接続、切替、差異を中心に記す。

### 0. 三つの検査系を混同しない

この実装には、単一の「unbound チェッカ」ではなく、次の三系統がある。

1. **term core (`Tc`)**：`src/term/**` の hash-cons 済み de Bruijn 項、`ExprPtr`, `Expr::Local` を直接操作する構文ベースの検査器。型推論、WHNF、definitional equality (`def_eq`)、inductive 再生成、quotient 検査を担う。
2. **value core (`Vc`)**：普通の公理・定義・opaque・定理を、closure/environment を持つ semantic value `V = &Val` 上で検査する。ただし `Quot`, `Ind`, `Ctor`, `Rec` は必ず term core に橋渡しされる（`src/value_checker/session.rs:17-29,123-179`）。
3. **unbound 参照検査**：`src/checker/inductive.rs` の `Convert` が term 表現を `kernel::{Expr,Level}` と unbound の `Name`, `Shared`, `bind` に変換し、`ExportSession::validate` または `validate_export_dependencies` を呼ぶ。**term core の通常推論が unbound 上で動くわけではない**（`src/checker/inductive.rs:1-26,98-145,300-502`）。

native inductive の中でも term core は value core の `RecChecker` を呼ぶ。従って依存関係は一方向ではない。

```text
Core::Term
  └─ Tc：全宣言
       ├─ 普通の宣言：Tc の推論・WHNF・def_eq
       ├─ Ind/Ctor/Rec：Tc が block から仕様を再生成
       │    └─ well-formedness/recursor 等を Vc::RecChecker に一括依頼
       └─ 参照検査が必要な経路：unbound Adapter

Core::Value（CLI の既定）
  ├─ Axiom/Def/Opaque/Thm：Vc
  └─ Quot/Ind/Ctor/Rec：上記 Tc

arena 枯渇かつ fallback 許可時
  └─ arena を reset し、残り work budget で unbound 参照検査をやり直す
```

入口は `Core::{Term,Value}`, `CheckPath::{Primary,Fallback}` と `check_with_adapter`（`src/checker/mod.rs:49-149`）である。

---

### 1. 項・宣言・可視性・cache の土台

#### 1.1 term core の項表現

`Expr` は `Var`, `Sort`, `Const`, `App`, `Lam`, `Pi`, `Let`, `Proj`, `NatLit`, `StrLit`, `Local` を持つ。hash-cons により、子の構文等価性をポインタ等価性として使える。`App`・binder・`Let`・`Proj` には loose bound variable の support と local の有無に関する metadata も畳み込まれる（`src/term/expr.rs:16-78,181-230`）。これが不要な代入・WHNF・cache key 作成を避ける基盤である。

- 自由な de Bruijn `Var` は closed-term `infer` ではエラーであり、binder の中は `infer_contextual` が扱う。
- `Local { id, ty }` は検査器が binder を開いたときの仮定。入力 export の closed 項を unbound に変換する際には現れてはいけない。
- `NatLit` は big natural、`StrLit` は文字列を保持し、常に `Nat.succ` の長鎖へ正規化するわけではない。

宣言は `Axiom`, `Quot`, `Thm`, `Def`, `Opaque`, `Ind`, `Ctor`, `Rec`。delta 展開可能なのは `Def` と `Thm` で、定理は `Hint::Opaque`、`Opaque` は展開不可である（`src/term/decl.rs:91-124`）。inductive の parameter/index/nested 数、再帰 metadata、flags、recursor rules は入力 metadata として検査対象になる。

#### 1.2 `limit` による可視性

`Tc::declar(n)` は `n.decl_idx() < self.limit` の宣言だけを返す（`src/checker/mod.rs:641-654`）。未知定数だけでなく、**自己参照と後方参照も unknown として見えなくなる**。inductive 検査ではこの値を段階的に動かす。

```text
b.start      block より前だけを見て inductive type を検査
b.types_end  inductive type も見て constructor を検査
b.ctors_end  constructor も見て recursor type/premise を生成
b.end        全 recursor を見て computation rule を検査
```

実装箇所は `src/checker/native_inductive.rs:405-434`, `src/checker/native_inductive/recursor.rs:134-211`。

#### 1.3 `Tc` の状態と cache

主な cache は次の通り（`src/checker/mod.rs:155-188`）。

| cache | key → value | 意味 |
|---|---|---|
| `infer_cache[2]` | closed `ExprPtr` → type | full check / type-only の二系統 |
| `open_infer_cache[2]` | `(ExprPtr, 実際に参照する env 項の Vec)` → type | open term の型推論 |
| `support_cache` | `ExprPtr` → 整列済み de Bruijn support | 上の key の自由変数集合 |
| `whnf_core_cache` / `whnf_cache` | `ExprPtr` → term | core reduction のみ / nat・delta を含む WHNF |
| `unfold_cache` | `ExprPtr` → `Option<ExprPtr>` | delta 展開可否と結果 |
| `eq_cache` | 順序対の集合 | **true のみ**を双方向に登録 |
| `fail_cache` | 順序対の集合 | 引数 probe の「不明/失敗」。項の非等価ではない |
| `rec_cache` | recursor 名・levels・正準化済み全引数 → term | iota 結果 |
| `argument_support` | `(定数名, 引数個数)` → bool mask | 本体が実際に使う引数 |
| `conversion_locals` | `(binder depth, domain)` → local | 同じ深さの sibling scope で local を再利用 |
| `let_vals` | local id → value | Nat let 等で作った local の head-only zeta |

`reset_declaration_state` は、宣言をまたぐと可視性が変わるこれらの cache と `RecChecker` を消し、work を宣言の初期 budget に戻す（`src/checker/mod.rs:283-332`）。特に `unfold_cache` は declaration scope 内でしか妥当でない。`Arena` と `Store` は保持する。

---

### 2. エンジン選択と fallback

#### 2.1 CLI の既定と用語

`fast::Config` は `term_core=false`, `fallback=false` が既定で、既定は **value core・arena fallback なし**。`native_only = !fallback` なので、`native_only` は「native inductive を使うか」ではなく「arena 時の参照検査 retry を禁じるか」を表す（`src/fast.rs:25-45,103-124`）。

`Limits::default()` は 100,000,000 steps・256 MiB、`nl-fast` 側の既定は 200,000,000 steps・4096 MiB と別である（`src/checker/mod.rs:35-46`, `src/fast.rs:21-25`）。

#### 2.2 term core の arena fallback

`check_with_adapter` の本質は次である（`src/checker/mod.rs:104-149`）。

```text
(result, remaining) = check_shared(store, arena, idx, limits, adapter)
limits.steps = remaining

if result == Declined(Exhausted(Arena))
   && !native_only && !store.flagged:
    arena.reset()
    check_existing_only(store, arena, idx, limits, adapter)
    成功なら CheckPath::Fallback
else:
    成功なら CheckPath::Primary、失敗はそのまま返す
```

重要な条件は以下である。

- retry するのは **Arena 枯渇だけ**。Work/Stack 枯渇、Rejected、Unsupported では retry しない。
- work は **残量を引き継ぐ**。参照検査で budget が復活しない。
- `store.flagged`、すなわち format 3.2 の inductive flags を含む export では、この arena fallback を禁止する。参照側は flags を扱えないためで、`Store` にもその旨が明記される（`src/term/intern.rs:347-360`）。
- arena reset 後は `Tc` の推論経路を再実行するのではなく、`check_existing_only` から直接 unbound 参照検査へ入る。
- `CheckPath::Fallback` はこの外側の arena recovery を表す。後述の nested inductive の内部的な参照検査 retry は `Primary` のままである。

#### 2.3 value core の振り分けと session 再利用

`Session::check` はまず宣言種別を見る（`src/value_checker/session.rs:123-179`）。

```text
Quot / Ind / Ctor / Rec:
    checker::check_shared(...)             // Tc を同じ arena 上で実行
    Arena 枯渇かつ fallback 許可なら reset → check_existing_only
    それ以外の失敗はそのまま返す

普通の宣言:
    直前の成功 State を last < idx かつ next_local < 2^31 なら再開
    Vc::check(idx)
    成功：Ctx と durable Tables を State として suspend
    Arena 枯渇かつ fallback 許可：reset → check_existing_only、残り steps を渡す
    その他：結果をそのまま返す
```

`State` は arena lifetime を一時的に消去して保存し、再開時に `arena.epoch()` が一致することを確認する。reset や epoch の異なる arena に古い `ExprPtr`/`V` を流用しない設計である（`src/value_checker/session.rs:35-78`）。失敗後や順序が戻る場合には State を再利用しない。

#### 2.4 外側の warm-session retry との違い

`fast.rs` は別の recovery も持つ。session の arena が宣言 budget の 1/16 を超えて warm な状態で Arena 枯渇した場合、session を reset して **同じ core の検査全体を最初から**やり直す。また Term core 使用時、失敗時、session の確保量が `session_mib` を超えた時に reset する（`src/fast.rs:267-355`）。これは unbound への fallback ではない。

---

### 3. 宣言検査と型推論

#### 3.1 宣言種別ごとの本体

`Tc::check_in` は最初に arena 上限を確認して state を reset し、`uparams = d.uparams`, `limit = idx` とする（`src/checker/mod.rs:334-370`）。

| 宣言 | term core の検査 |
|---|---|
| `Axiom(i)` | `check_type(i.ty)` |
| `Def(i,v,_)`, `Opaque(i,v)` | 型が sort であること、`infer(v)` と宣言型の `def_eq` |
| `Thm(i,v)` | 上記に加え、宣言型が Prop であること |
| `Quot(i)` | 型の well-formedness に加え `check_quot` による固有 signature/prerequisites 検査 |
| `Ind/Ctor/Rec` | `check_inductive`。block の先頭以外では no-op |

通常の `check_value` は `vt = infer(v, false)` として `def_eq(vt, ty)` を要求する。`is_prop(e)` は `infer(e,true)` の WHNF が `Sort l` で `l ≤ 0` かを調べる（`src/checker/mod.rs:372-451`）。「型の句読点が `Prop` に見えるか」ではなく universe の semantic な比較である。

inductive block は `Store::blocks` の `[start, types_end, ctors_end, end)` を一単位とし、`idx == block.start` で一度だけ検査する（`src/checker/inductive.rs:62-97`）。そのため import 上の Ctor/Rec ごとに同じ block を再検査しない。

#### 3.2 full check と `only=true`

`infer(e, only)` は二つの強度を持つ（`src/checker/mod.rs:453-529`）。

- `only=false`：universe parameter の所属、application の引数型、let の型と値などを full check する。
- `only=true`：型を取り出すための軽量経路で、定数の universe 引数個数は確認するが、各 level が現 scope の parameter に属するか、application 引数が domain に合うか等は省略する。

cache の包含関係は非対称である。

```text
full cache にあれば、full / type-only のどちらからも使える
only cache の結果は only の要求にだけ使える
結果は infer_cache[usize::from(only)] に保存する
```

open term の `open_infer_cache` も同じ規則である。`only=true` は WHNF や `ensure_pi` を一切行わないという意味ではない。

#### 3.3 各構文の推論

`src/checker/mod.rs:469-529` の分岐は次の通り。

- `Var`：unexpected bound variable として reject。
- `Local`：保持する `ty` を返す。
- `Sort u`：`Sort (succ u)`。full では `u.params_in(uparams)` を確認。
- `Const c ls`：`declar(c)` で可視性を確認し、`ls.len == uparams.len` を確認。full では各 universe を検査し、宣言型へ universe 代入する。
- `App`：後述の遅延代入版 application 推論。
- `Lam/Pi/Let`：`infer_contextual`。
- `Proj`：後述の structure/proof 制約付き推論。
- `NatLit/StrLit`：それぞれ組込み `Nat`/`String`（universe なし）を型とする。

literal type は単に名前を信用せず、その型の型が `Sort 1` と `def_eq` かも確認する。組込み定数が欠けていれば reject である（`src/checker/mod.rs:531-541`）。

#### 3.4 closed application：必要になるまで代入しない

`infer_app` は application spine を `(f,args)` に分解し、`j` で「`ft` がまだ代入していない引数列の先頭」を追跡する（`src/checker/mod.rs:543-574`）。

```text
ft = infer(f, only); j = 0
for i in 0 .. args.len:
    if ft が syntactic Pi でない:
        ft = inst(ft, args[j..i])
        ft = ensure_pi(ft)       // 必要時だけ WHNF
        j = i
    (domain, body) = ft as Pi
    if !only:
        expected = inst(domain, args[j..i])
        require def_eq(infer(args[i], false), expected)
    ft = body                     // body は開いたまま保持
return inst(ft, args[j..])
```

連結した application で毎回 body 全体を substitute しないことが、深い application/beta ladder のコストを抑える。

#### 3.5 contextual inference：support だけを cache key にする

`support(e)` は loose `Var` の index を集め、binder の中では body support を一つ下げ、sort + dedup する（`src/checker/contextual.rs:7-41`）。`infer_contextual` の key は `(e, relevant)` で、`relevant` は support に現れる index に対応する env 項だけである（同 `:52-67`）。

```text
slots = support(e)
relevant = [ env[env.len - 1 - i] | i <- slots ]
key = (e, relevant)
```

ここで env entry は仮定 local だけでなく、let では値そのものにもなる。無関係な sibling binder の型や値が変わっても cache を共有できる。support から env を参照できなければ out-of-scope `Var` として reject する。

各分岐（`src/checker/contextual.rs:87-176`）：

- `Var i`：`env[len-1-i]` の型を推論。
- `App`：head/arg を `infer_under` で再帰し、各引数後に dependent body へ代入する。`body.closed()` なら代入を省く。
- `Lam`：full なら domain が sort か検査し、fresh local を env に push。本体の結果から local を抽象して `Π domain. result` を返す。
- `Pi`：domain sort と body sort を求め、結果は **`Sort (imax u v)`**。この場合は Pi 型そのものではなく、その sort を返す。
- 通常の `Let`：full なら宣言型と値を検査し、値を env に積んで body を推論する。結果に let を残さない zeta 型推論である。
- full かつ syntactic な型が `Nat` の `Let`：値ではなく `let_local(ty,value)` を env に積み、結果を local で抽象してから値を代入する。コメントにある通り、body 内を closed literal と誤認して巨大 Nat 計算を強制しないための特別経路である。
- その他の構文：現在 env で instantiate して closed `infer` に戻す。

#### 3.6 projection の型と Prop 制約

`infer_proj(name, idx, s, only)` の手順は `src/checker/mod.rs:576-636` にある。

1. `st = infer(s)` とし、`st` が Prop かを先に保存。
2. `st` を WHNF して application head が `Const name` で、引数がちょうど inductive parameters 個か確認。
3. `projectable(name)` を要求。単一 constructor・index なしが前提で、flags があるときは `PROJECTIONS` が必要（`src/checker/env.rs:40-61`）。
4. constructor 型から parameter 用 Pi を strip して parameters を代入。
5. 目的 field まで進む。前の field が後の body に依存する場合だけ `Proj name i s` を body へ代入する。WHNF で次の Pi を露出する。
6. **structure 自体が Prop なら、取り出す field 型も Prop でなければ reject**。依存する中間 field にも同じ判定を行う。
7. 最後に目的 field の domain を返す。

この制約により、transport 等で Prop と見えている値から data field を projection で取り出せない。単なる「constructor application から引数を取る」簡易推論では不十分である。

---

### 4. WHNF と reduction

#### 4.1 二層構造

- `whnf_core`：zeta/beta/iota/projection と let-local の head-only zeta。delta と big-Nat primitive は含まない。
- `whnf`：`whnf_core → reduce_nat → delta unfold` を停まるまで繰り返す。

実装は `src/checker/whnf.rs:14-182`。

`whnf_core` の分岐：

- `Let`：連続する let を `values` に順次 instantiate しながら集め、body に一括代入して再帰。
- `App`：head を core WHNF へ。lambda なら食べられるだけの複数引数をまとめて beta し、残りを再適用。head 不変なら recursor/quot reduction を試す。head が変化した場合は application を組み直して再帰。
- `Proj`：constructor projection に reduction できれば結果を再帰。
- `Local`：`let_vals` にあるものだけ値の core WHNF へ。普通の仮定 local は不変。
- 他の syntactic form は不変。

`reduce_binders` は beta/let が連続する間、substitution environment を body の外に保持する。`Let` では値を現 env で instantiate して env に追加し、`App` の全引数を連続 lambda で消費できる場合も値だけを instantiate して env を延長する。構文が必要になった時点で初めて `inst(body,env)` する（`src/checker/whnf.rs:93-127`）。

`whnf` は `Var/Sort/Pi/Lam/NatLit/StrLit` と値を持たない local を即返す。それ以外は訪れた node を `path` に覚え、最後に全 node から最終結果へ cache する（`src/checker/whnf.rs:130-179`）。

#### 4.2 delta 展開と hint

`unfold_uncached` は application head の定数を `limit` までの宣言から探し、`Def/Thm` の本体を universe instantiate し、application 引数を再適用する。宇宙引数個数が違えば展開しない（`src/checker/whnf.rs:183-220`）。

`delta_hint` も正しい universe 引数個数を持つ展開可能定数にだけ hint を返す。lazy delta の優先順は `unfold_order`（`src/checker/env.rs:88-103`）：

- `Abbrev` を先に、`Regular` を次に、`Opaque` を最後に開く。
- 両方 `Regular(height)` なら数値の大きい側を先に開く。
- 同順位なら両側を開く。ただし lazy delta 内の same-head `Regular` application は、両側を開く前にもう一度引数 probe を試す。

#### 4.3 projection・quotient・recursor

##### projection

projection 対象を `whnf` し、文字列 literal なら `String.ofList` 形式に変換して再度 WHNF する。constructor head なら `args[num_params + idx]` を返す。引数が不足していれば `.get` により不還元である（`src/checker/whnf.rs:222-239`）。

##### quotient computation

`Quot.lift` の major index は 5、`Quot.ind` は 4、適用する function の位置は 3、`Quot.mk` の arity は 3（`src/term/names.rs:3-8`）。major を WHNF して正確に `Quot.mk α r a` なら、

```text
Quot.lift α r β f h (Quot.mk α r a) 余剰引数
    ↦ f a 余剰引数
```

とする。`mk` の head 名と arity が一致しない、major がまだ無い、という場合は不還元（`src/checker/whnf.rs:241-266`）。

##### inductive recursor

`major_idx = num_params + num_motives + num_minors + num_indices`（`src/term/decl.rs:66-73`）。`reduce_ind_rec` の手順は `src/checker/whnf.rs:268-327`。

1. major 引数が未供給なら不還元。
2. `rec.is_k` なら `expose_ctor_when_k` で、型レベルから唯一の fieldless constructor を構成できるか試す。
3. structure eta が使えるなら、major の WHNF **より先に** `ctor params (proj 0 major) ...` を作る。まだ WHNF を持たない major も還元できるようにする工夫である。
4. それ以外は major を WHNF し、`NatLit` は `Nat.zero` または `Nat.succ (n-1)`、`StrLit` は `String.ofList` 形式へ翻訳。通常は structure からも constructor を露出する。
5. constructor head に対応する rule を探す。universe 引数数が違う、constructor field 引数が不足する場合は不還元。
6. rule RHS を recursor universe で instantiate し、次の順で適用する。

```text
recursor の [params + motives + minors]
→ constructor の最後の nfields 引数
→ major より後の recursor 余剰引数
```

parameter や余分な major application を rule field として渡さないため、field は `margs[margs.len-nfields..]` から取る。cache key は recursor 名、levels、canonical major に置き換えた全引数である。

`eta_major` は、literal や既に constructor head の major を除外し、`structure_like` かつ recursor levels が inductive levels + 1 の場合にだけ働く。先頭の elimination universe を落として constructor を作り、parameters は recursor 引数から取る（`src/checker/whnf.rs:329-356`）。

`expose_ctor_when_structure` では、対象が Prop の場合は constructor を露出しない。型を見て単一 constructor であっても、Prop から data を得る近道を作らない（`src/checker/whnf.rs:381-407`）。`structure_like` は flags があると `ETA`、ない旧形式では `!is_rec` に依存し、いずれも単一 constructor・index なしである（`src/checker/env.rs:40-61`）。

#### 4.4 Nat/String の等価判定用変換

- `nat_to_ctor(0) = Nat.zero`、正の `n` では `Nat.succ (NatLit (n-1))`。一つ分しか構文的 constructor を作らない。
- `str_to_ctor(s)` は Unicode scalar を後ろから走査し、`Char.ofNat (codepoint)` を `List.cons` してから `String.ofList` を適用する。`List` の universe は 0 を明示する。

実装は `src/checker/whnf.rs:409-447`。これらは全面正規化ではなく、recursor/projection/defeq がコンストラクタを必要とする場面の遅延変換である。

---

### 5. conversion / definitional equality

#### 5.1 全体の順序

`def_eq` は pointer equality または `eq_cache` で即 true を返し、それ以外を `def_eq_core` に通す。成功時だけ `(t,s)`, `(s,t)` を双方 cache する（`src/checker/defeq.rs:26-41`）。core の分岐順は意味と性能の両方で重要である（同 `:207-294`）。

```text
1. quick：同形 Lam/Pi binder、Sort、literal、pointer/cached equality
2. Bool.true の特別な「local を含まない項」の short-circuit
3. proof irrelevance（明らかに proof でないものは静的に除外）
4. 同じ定数 head の application：bounded な引数 congruence probe
5. whnf_core を両側へ；変化があれば再び quick
6. lazy delta（Nat offset/primitive と hint 順展開を含む）
7. rigid Const / Projection の比較
8. 必要なら core WHNF をもう一度行い、変化時に core へ再帰
9. application congruence
10. 関数 eta（両方向）
11. structure eta（両方向）
12. 部分適用された constructor/recursor の eta
13. String literal ↔ String.ofList の展開比較
14. unit-like 判定
```

`quick` は Lam 同士・Pi 同士を `def_eq_binding`、Sort を universe equality、Nat/Str literal を値の比較で決める（`src/checker/defeq.rs:135-150`）。Bool の分岐は、右側 `s` が直接の `Bool.true`、左側 `t` が `Expr::Local` を含まず、かつ `whnf(t)` が直接の `Bool.true` になる場合に true を返す特別経路である（同 `:214-220`）。

#### 5.2 binder 比較は一気に開き、local を深さで再利用

`def_eq_binding` は同じ種類の Lam または Pi が続く限りループで開く（`src/checker/defeq.rs:152-205`）。

- 各段で右側 domain をこれまでの locals で instantiate し、左側 domain と `def_eq`。
- body が pointer equal なら、その時点で true。
- どちらかの body が binder を使うなら `(conversion_depth, right domain)` で local を再利用。どちらも使わないなら代入値として到達しない `Prop` を dummy に使う。
- 最後に残りの body を一括 instantiate して `def_eq` へ。
- `ConversionScope::drop` が depth を必ず元へ戻すので、再帰失敗や probe 枯渇で depth が汚染されない。

同じ深さの sibling で local を共有しつつ、異なる深さでは別 local にすることで、binder の別名化と cache 効率を両立させる。

#### 5.3 proof irrelevance の前に静的フィルタを置く

`proof_irrel(t,s)` は `tt = infer(t,true)` が Prop なら、`infer(s,true)` と `tt` の `def_eq` を返す。同じ Prop の値なら等しい（`src/checker/defeq.rs:323-329`）。

ただし全ての比較で高価な型推論をしないため、`statically_not_proof` が `Sort`, `Pi`, literal、および syntactic に Sort や正の universe を持つことが分かる head application/local を除外する（同 `:297-321`）。`positive` は `Succ`, `Max`, `IMax` を構文的に見る簡易判定で、universe solver をここで動かさない（`src/checker/env.rs:106-116`）。

#### 5.4 bounded congruence probe は「非等価証明」ではない

同じ定数 head・同じ universe levels・同じ引数個数の展開可能 application は、delta する前に引数だけの比較を試す（`src/checker/defeq.rs:215-224`）。

`probe_args` の仕様（同 `:63-97`）：

- 外側の probe で `probe_remaining` を通常 2048 steps、特定の小さい projection-like body では 32 steps に設定。
- nested probe は同じ残量を共有する。
- probe 固有の枯渇は `fail` を設定しない `Stop` で表し、**false＝この推測では決まらない**として delta/eta へ進む。
- 通常の rejection/exhaustion は `fail` があるので外へ伝える。
- 不等または不明だった順序対を `fail_cache` に双方向登録し、同じ推測の繰り返しだけを防ぐ。通常の reduction や eta を無効化しない。

`small_delta_body` は、消費分の lambda を落とした後、projection を剥がした head が `Var` で、body が binder/let を含まず概算 8 node 以下の場合を選ぶ（同 `:99-133`）。

`relevant_arguments` は定義本体の syntactic support を見て、lambda で消費されるが本体に現れない引数を比較対象から外す。cache key は `(定数名, 引数個数)`（`src/checker/defeq.rs:408-431`）。`fail_cache` と `eq_cache` が別物である理由はここにある。

#### 5.5 lazy delta と Nat offset

`lazy_delta` は次をループする（`src/checker/defeq.rs:352-390`）。

1. 両方が Nat zero 相当なら true。両方の predecessor が取れるなら再帰比較。
2. 両側とも local を含まなければ big-Nat primitive reduction を左右の順に試す。
3. 片方だけ delta 可能ならその側を `unfold → whnf_core`。
4. 両方可能なら hint 順で片側または両側を展開。同じ `Regular` head なら先に引数 probe。
5. `quick` で決まれば返し、そうでなければ続行。

`nat_pred` は正の `NatLit n` を `n-1`、`Nat.succ x` を `x` にする。巨大な Nat literal を successor 列に展開せず、同じ offset を一つずつ剝がす（`src/checker/defeq.rs:331-349`）。

#### 5.6 eta、部分適用、unit-like

- **関数 eta**：片方だけ lambda の時、もう片方の型が Pi であることを推論して `λx. s x` と比較（`src/checker/defeq.rs:485-497`）。
- **structure eta**：片側が parameter+field を全て持つ structure constructor なら、両者の型が等しいことを確認し、`proj i t` と各 field を比較する（同 `:499-516`）。
- **partial eta**：structure constructor の部分適用、または major までしか引数のない K/structure recursor が一方にあれば、両者の Pi domain を比較し、fresh local を両側へ適用する。`eta_open` で同一順序対の再展開を止める（同 `:544-580`）。
- **unit-like**：`Π` を fresh local で貫いた先が `structure_like` で、全 field が proof または再帰的に unit-like なら、その型の値同士を等しくできる。最後に両者の型の equality は別途要求する（同 `:582-628`）。

String literal は `String.ofList` head とだけ lazy に比較する。常に文字列をリストへ展開する必要はない（`src/checker/defeq.rs:518-542`）。

---

### 6. native inductive：宣言を信用せず block から再構成する

#### 6.1 全体パイプライン

`check_block` の流れは `src/checker/native_inductive.rs:405-434` に集約されている。

```text
block_members              区間・名前・各分類・空 block を検査
universe parameters        distinct か確認
check_types                共通 params, indices, result level, Family を構築
block_flags                flags の整合性を検査
check_ctors                fields, 宇宙 bounds, positivity, return type, nested 展開
member_flags               K/PROJECTIONS/ETA と実形状を照合
elim                       elimination level, K, rules の有無を導出
premises                   motives, majors, minors, IH を生成
check_recursors            型・metadata・computation rules と照合
```

`Block` の先頭～`types_end` が全て `Ind` でない場合は native expansion ではなく `check_existing` を使う（`src/checker/inductive.rs:62-79`, `src/checker/native_inductive.rs:398-403`）。

#### 6.2 Family と形の表現

`Family` は元の mutual type 名に加え、nested occurrence ごとの auxiliary type を保持する（`src/checker/native_inductive.rs:43-104`）。

- `names`：元の mutual family。
- `aux`：`J Ds` を一時的に表す fresh local。展開中はこの local で family 参加を扱う。
- `apps`：各 auxiliary local が表す実際の `J Ds`。最終的な recursor term では `restore` で元へ戻す。
- `num_indices`, `levels`, `params`：family application の合法性を判定するための情報。

`Family::application(e)` は、head が元の family 定数または auxiliary local で、parameter levels と parameter 実引数が正確に一致し、index 数が一致し、index 内に family occurrence を含まない場合だけ `(owner,indices)` を返す。constructor の穏当な再帰出現と不適切な出現の判別に使う。

`Shape` は constructor 名、parameter を適用した head、field locals、return indices、owner member を保持する。nested members を含めて一元化することで、後の motives/minors/rules を同じアルゴリズムで作れる。

#### 6.3 telescope と binder の特殊処理

`telescope` は syntactic Pi が続く間、body を毎回 substitute せず fresh local だけを積む。non-Pi になって初めて、開いた分を body に代入して WHNF し、また Pi が露出すれば続ける（`src/checker/native_inductive.rs:173-193`）。

`binder_ty` は Lean の生成物と binder ごとに一致させるため、次を剥がす（同 `:195-220`）。

- `outParam T`, `semiOutParam T` → `T`
- `optParam T default`, `autoParam T tactic` → `T`
- その他はそのまま。条件に一致する間は繰り返す。

最初の mutual type は `open_params` で canonical parameter locals を作り、残りの type/constructor は `consume_params` で **同じ parameter locals と domain の `def_eq`** を要求する。これで mutual member が見た目だけ似た別 parameter telescope を持つことを防ぐ（同 `:222-283`）。

#### 6.4 inductive types の検査

`check_types` は `src/checker/native_inductive.rs:524-573` の順で動く。

- 全 member が同じ universe parameters、parameter 数、nested 数、`all` 名リストを持つ。
- 各型の well-formedness はまず value core に `RecCheck::Sort` を一括依頼。
- parameter の残りを telescope して index locals と最終 `Sort level` を得る。
- index 数は metadata に一致し、mutual member の result level は semantic に等しい。
- value core が Rejected した場合は、term core でも各 `sort_of` を実行して原因を再判定。term core まで受け入れたのに value core だけが拒否したなら `Internal("the cores disagree on an inductive")` とし、勝手に一方を採用しない。

#### 6.5 constructors：宇宙・positivity・metadata

`check_ctors` は元の types を順に、その後に発見順の nested auxiliary types を処理する（`src/checker/native_inductive.rs:575-695`）。この順序が motives/minors と export の順番を一致させる。

ここでの `zero` という仮引数名には注意が必要である。呼出し側は `result_is_zero = is_zero(result_level)` とは別に、**宇宙 bound の免除条件** `unbounded = result_is_zero && (flagsが無い || IMPREDICATIVE)` を計算し、それを `check_ctors(..., zero=unbounded)` に渡す（`src/checker/native_inductive.rs:419-427`）。従ってこの関数内の `zero` は単なる「result level が zero」ではない。

各 constructor について、value core に universe bound まで一括確認させるのは `!unbounded && pis(c.ty) >= num_params + num_fields` の場合で、そのとき `RecCheck::Ctor`、それ以外は `RecCheck::Sort` を使う（同 `:596-610`）。そして `cs.bound = !(ctors_wf && bounded)` で、term core 側の field universe 検査を `cs.bound && !cs.zero` の時だけ実行する。value core が未検証/拒否した部分や、syntactic Pi としては判定できない部分を、term core が取りこぼさないための二重条件である。

各元 constructor について：

1. listed constructor が存在し、owner・constructor index・universe params・parameter 数が一致する。
2. canonical parameters を consume。
3. nested があれば expand。
4. `shape` で fields と return を解析。
5. field 数が metadata と一致する。

nested 由来の constructor は、既に可視な実 inductive の constructor 宣言から型を取り、nested levels/parameters を instantiate した後、同じ `shape` を通す。最後に「元 members の constructor 総数＝入力 constructors 総数」で余分な constructor を排し、`num_nested == 発見した auxiliary type 数` を要求する。`is_rec` と `is_reflexive` も実際の出現から再計算して照合する。

`shape` の検査（同 `:697-734`）：

- 必要なら field universe が inductive result universe 以下。
- `check_positivity`。
- family を含む field があれば recursive、それが Pi なら reflexive も記録。
- return type が `Family::application` で正しく認識でき、owner が constructor の属する member と一致する。

positivity は field 型を WHNF してから（同 `:346-372`）、

```text
family occurrence が無い                     → OK
Π d. body で d に occurrence が無い           → fresh local を入れて body を再帰検査
それ以外で family application として正当       → OK
それ以外                                     → invalid recursive occurrence
Π domain に occurrence がある                 → negative inductive occurrence
```

value core の宇宙判断を使える場合にも、`RecCheck::Ctor(ty,np,result_level)` は parameter を超える各 binder の sort が result level 以下かを検査する（`src/value_checker/decl.rs:145-169`）。syntactic Pi 数が足りる等の条件で、value core で保証できなかった分は term core 側 `shape` の `cs.bound` が補う。

#### 6.6 nested inductive の展開

`expand` は `Family::occurs` が無い部分木をそのまま返し、App/Pi/Lam/Let/Proj を再帰する。App では **まず外側の application 全体**を `nested_occurrence` にかけ、置換できたらその内部を再 traverse しない。これは Lean `replace_all_nested` の順序である（`src/checker/native_inductive.rs:736-782`）。

`nested_occurrence` は、head が family 自身ではない既存 inductive `J` で、少なくとも `J` の parameters がそろい、その parameters の一部に現在 family が出現する場合を探す（同 `:784-817`）。

- nested parameters は constructor-local variables を含まず closed でなければならない。
- 同じ `J Ds` が既にあれば auxiliary member を再利用。
- 新規なら `add_nested`。出現を `aux[k] 残り引数` に置き換える。

`add_nested` は `J` だけでなく `J.all` の **mutual family 全員を順番に** member に追加する（同 `:819-886`）。各 member で parameter 数・universe parameters を照合し、parameters `Ds` を instantiate して indices/result sort を得る。result level は現在の block と等しいことを要求する。`aux` local と `apps = J Ds` の対応、`num_indices`, `Nested { ind,levels,ds,indices }` を保存する。

#### 6.7 flags は独立に検査する

flags の入力は信頼しない（`src/checker/native_inductive.rs:436-496`）。

- mutual 全員で flags の有無を一致させ、`IMPREDICATIVE` と `LARGE_ELIM` の bits を一致させる。
- `IMPREDICATIVE` は result level が zero のときだけ許可。
- `K`：単一 type、単一 fieldless constructor、Prop、先頭 member にだけ許可。
- `PROJECTIONS`：単一 constructor、index なし、非 impredicative。
- `ETA`：`PROJECTIONS` かつ `!is_rec`。
- nested メンバーでも Prop の fieldless K 形状、impredicative block での nested projections を検査。

旧形式で flags が無い場合は別途 derived policy を使い、新形式では「flags の形が正しい」ことと「それを reduction に使う」ことを一貫させる。

#### 6.8 elimination の導出

`elim` は `src/checker/native_inductive/recursor.rs:12-81`。まず result universe の全 parameters を 0 に置き、依然 zero でないかを `positive` とする。

flags がある場合：

- `large = LARGE_ELIM`。
- 制約は `!large || (!IMPREDICATIVE && small)`。すなわち large elimination を許すには、非 impredicative であることに加えて `small` が必要。ここで `small = positive || (元の type が単一 && (constructor数==0 || constructor数==1 && flagsに KまたはETA がある))`。
- `k = K`。
- computation rules は `large` の時だけ要求。

flags が無い場合は共有 predicate `forced_elimination` を使う（`src/kernel/inductive/elim.rs:14-27`）。ここでの `members` は nested を含む展開後の family 数、`constructors` は展開後の全 `shapes` 数である。

```text
positive                         → Some(true)
members > 1 or constructors > 1 → Some(false)
constructors == 0               → Some(true)
その他                          → None（唯一 shape の field を調べて決定）
```

未決の場合、最初の shape の全 field が Prop か、return indices に現れる local なら large。K は `Prop && members==1 && 単一 constructor && fields==0`。rules は旧形式なら生成する。

large の recursor universe parameters は `[fresh_elim_level] ++ inductive_uparams` で、fresh level が元の list に現れず、先頭が actual `Level::Param` であることを検査する。non-large なら parameters は inductive と同じで elimination level は 0（`src/kernel/inductive/elim.rs:38-41` も参照）。

#### 6.9 motive・minor・IH の生成

`premises`（`src/checker/native_inductive/recursor.rs:82-132`）は各 member に対して、

```text
Major_m   : I_m params indices_m
Motive_m  : Π indices_m (x : I_m params indices_m). Sort elim
```

を生成する。auxiliary member の type head には `fam.apps` を使う。

各 constructor shape の minor premise は、

```text
Π fields.
Π (各再帰 field に対応する IH).
Motive_owner return_indices (Ctor params fields)
```

である。field `x : Π ys. I_owner params js` が再帰 field なら、

```text
IH_x : Π ys. Motive_owner js (x ys)
```

を fields の直後、constructor ごとの順に追加する。`recursive_field` は field telescope の終端が正当な family application の場合だけ再帰 field とみなす。

aux local を含む中間表現から出力する際は、必ず `restore` → `abstract_locals` → 逆向き binder 構築を行う。`bind` と `bind_after` は Pi/Lambda を切り替えられる共通部品である（`src/checker/native_inductive.rs:286-344`）。

#### 6.10 recursor 型と computation rule の照合

recursor 名は元の各 `I.rec`、nested は最初の type を基底に `I.rec_1`, `I.rec_2`, ... とする（`src/checker/native_inductive/recursor.rs:149-158`）。各 owner で次を検査する。

- recursor が存在し、`all`, universe params、param/index/motive/minor 数、`is_k` が導出結果に一致。
- 型は `Π params motives minors indices (major). Motive_owner indices major` に一致。
- rules 数は elimination policy が要求する場合に自分の constructors 数、そうでない場合 0。
- rule の constructor 名と field 数・順序が一致。

 computation rule の期待 RHS は、

```text
minor fields IH_1 ... IH_n
```

ここで再帰 field `x` の IH には、対応する owner の recursor を

```text
rec_owner params motives minors recursive_indices (x locals)
```

に適用し、さらに field の function locals に抽象したものを渡す。最後に prefix を Lambda で閉じて、入力 rule RHS と照合する（同 `:180-207`）。

照合そのものも value core に一括依頼する。

- `RecCheck::Type(actual,want)`：`same` でなければ actual が well-formed で、`def_eq(actual,want)`。
- `RecCheck::Rule(rhs,want)`：`same` でなければ `typeof(rhs) ≡ typeof(want)` かつ `rhs ≡ want` の両方。

`same` で完全に一致する生成型・rule は、Lean が自身の生成物を信頼するのと同じく再検査を省略する（`src/value_checker/decl.rs:170-209`）。

value core が Rejected を返した場合、term core は **最初に拒否された obligation から後ろ**を再判定して理由を得る。term core も失敗すればその rejection/internal decline、残りも全部通ったのに value だけ拒否なら Internal error とする。`limit > 現在値` への後退や batch 失敗では共有 `RecChecker` を捨て、steps は双方向に引き継ぐ（`src/value_checker/decl.rs:212-267`, `src/checker/native_inductive/recursor.rs:219-278`）。

#### 6.11 nested block の参照検査 retry

native block の結果が失敗でも、次を全て満たすときだけ `check_existing` へ再判定する（`src/checker/inductive.rs:72-95`）。

1. block が `num_nested > 0`。
2. native 失敗が `Rejected`。
3. message が `invalid inductive flags` で始まらない。

reference 側で受け入れられても `store.flagged` なら、参照側が flags を尊重できないため `Declined(Unsupported("nested block accepted only without its flags"))` とする。flag 自体の native rejection、Declined、Internal はこの経路で覆さない。

---

### 7. unbound 参照検査への Adapter

#### 7.1 `check_existing` の二つの形

`check_existing` は block（普通の宣言なら idx 単独の仮想 block）を作り、依存閉包を集めて target kind を決める（`src/checker/inductive.rs:98-145`）。

- `Adapter` あり：`adapter.session.begin(idx)` し、変換 cache と `ExportSession` を再利用して `session.validate`。
- なし：その呼出しの `Convert` で prefix/target を変換し、`validate_export_dependencies`。

kind は `Thm → Theorem`, `Opaque → Opaque`, その他 `Definition`。`Ind/Ctor/Rec` は変換時に単一 member ではなく、その `Store::blocks` 全体の `InductiveBlock` になる（同 `:314-356`）。

`Adapter` は同じ `Store` への pointer identity を assert する。`bridged` は validation 後に変換 expression cache が 65,536 entries を超えていれば `Convert` を作り直す（同 `:108-116,235-259`）。

#### 7.2 依存閉包を explicit に作る

`inductive_dependencies` は、target block の全ての型・展開可能本体・recursor RHS から探索する（`src/checker/inductive.rs:148-232,283-297`）。

- `Const` と `Proj` の inductive 名を declaration 候補へ。
- App/Pi/Lam/Let/Proj を traverse。
- Nat literal は `Nat`、String literal は `String`, `String.ofList`, `Char`, `Char.ofNat`, `List.nil`, `List.cons` への依存を追加。
- 名前に宣言 index が無ければ unknown dependency。`index < target.end` を要求し、target block 内部の相互参照は prefix に入れない。
- 外部宣言が inductive block に属すれば **block.start にまとめて依存**する。
- `ExportSession.contains(dependency)` 済みなら省く。
- 外部 `Opaque` は reduce できず自分の検査で既に検証されるため、依存としては型だけを辿る。target `Opaque` は本体も必ず辿る。
- `Quot` 依存では `Eq` と、適切に可視な `Quot`, `Quot.mk` も補う。

結果は `BTreeSet<u32>` なので prefix 順も deterministic である。

#### 7.3 term から unbound への写像

`Convert::expr` は `src/checker/inductive.rs:413-447`。各 `ExprPtr` を `Shared<KernelExpr>` に一度だけ変換して cache する。

| term | unbound kernel 表現 |
|---|---|
| `Var i` | `KernelExpr::Var(KernelName::bound(i,0))` |
| `Sort` | `KernelExpr::Sort(convert_level)` |
| `Const` | 名前を String 化し levels を変換 |
| `App` | 左右を `Shared` 化した `KernelExpr::App` |
| `Lam` | `KernelExpr::Lam(ty, bind(KernelName::new("x"),body))` |
| `Pi` | 同様に `KernelExpr::Pi` |
| `Let` | `KernelExpr::Let(ty,val,bind(...body))` |
| `Proj` | `KernelExpr::Proj(name,idx,e)` |
| `NatLit` | `KernelExpr::nat(n.clone())` |
| `StrLit` | `KernelExpr::Str` |
| `Local` | reject（imported closed declaration に現れてはいけない） |

再帰前に stack floor を確認する。name は anonymous からの Str/Num segment を集めて reverse し、**JSON array 文字列**として serialize する（同 `:358-380`）。universe declaration parameter list の各要素は必ず `Level::Param` でなければならない（同 `:382-411`）。

`Convert::block` は flags を除く各 metadata を `kernel::InductiveBlock` に移す。`InductiveType`, `Constructor`, `Recursor`, `RecursorRule` の型、levels、names、counts、nested/recursive/reflexive、K、rules を保持する（同 `:449-502`）。flags を参照検査側の意味づけに混ぜないことが分かる。

#### 7.4 budget と failure の変換

`with_work` は term core の `steps_left` を `Rc<Cell<u64>>` で reference kernel に渡し、終了後に同じ残量を書き戻す（`src/checker/inductive.rs:261-269`）。従って参照検査で消費した work も共通 budget から引かれる。

`accept` は `kernel::Error::Rejected` だけを `Failure::Rejected("declaration validation: ...")` に、その他の kernel error を `Declined(Unsupported("validation: ..."))` にする（同 `:271-281`）。fallback によって malformed body が素通しにならないのはこの直接再検査による。

---

### 8. quotient primitives

#### 8.1 prerequisites と Eq の固定

`check_quot` は name によって prerequisites を変える（`src/checker/quot.rs:75-91`）。

- `Quot`：なし。
- `Quot.mk`：可視な `Declar::Quot` の `Quot`。
- `Quot.lift`, `Quot.ind`：可視な `Quot`, `Quot.mk`。
- その他の `Declar::Quot` 名は最終的な signature 分岐で reject。

全てについて `Eq` を検査する。`Eq` は universe 一つ、constructor 一つで、

```text
Eq     : Π (α : Sort u) (a b : α). Prop
Eq.refl: Π (α : Sort u) (a : α). Eq α a a
```

と `def_eq` の型を持たなければならない（`src/checker/quot.rs:34-72`）。名前や constructor 数だけで primitive を認めない。

#### 8.2 許可する型

以下を構築して入力型と `def_eq` で比較する（`src/checker/quot.rs:92-149`）。

```text
Quot.{u} :
  Π (α : Sort u) (r : α → α → Prop). Sort (max 1 u)  // まずこちらを試す
```

上と等しくなければ旧来の `... . Sort u` も許可する。

```text
Quot.mk.{u} :
  Π (α : Sort u) (r : α → α → Prop) (a : α). Quot.{u} α r

Quot.lift.{u,v} :
  Π (α : Sort u) (r : α → α → Prop)
    (β : Sort v) (f : α → β)
    (h : Π a b. r a b → Eq.{v} β (f a) (f b))
    (q : Quot.{u} α r). β

Quot.ind.{u} :
  Π (α : Sort u) (r : α → α → Prop)
    (β : Quot.{u} α r → Prop)
    (m : Π a. β (Quot.mk α r a))
    (q : Quot.{u} α r). β q
```

universe parameter 個数も各分岐の条件に含まれ、違う種別の quotient declaration を同名の形だけで通さない。

WHNF 側の実際の computation rule は §4.3 の通りで、型検査と reduction を別々に実装する必要がある。

---

### 9. native Nat 演算

`reduce_nat` は head が `NatRed` に登録された定数で、引数が 1 個または 2 個の application にだけ働く。3 個以上、operator arity の不一致は不還元（`src/checker/whnf.rs:460-502`）。operand は `nat_val` で WHNF し、`NatLit` または `Nat.zero` のみを値として受け付ける。`Nat.succ` の任意の長鎖を big integer へ畳み込む処理ではない。

`src/checker/nat.rs:20-73` の演算：

- unary：`Nat.succ x = x+1`。
- binary：`add`, 切捨て `sub`, `mul`, `div`, `mod`, `gcd`, bit 単位 `and/or/xor`, shift, `pow`。
- zero 除算：`x/0 = 0`, `x%0 = x`。
- `beq`, `ble` は Nat ではなく、組込み `Bool.true/Bool.false` を返す。
- `shiftRight` は shift 量が `u64` に入らなければ 0。
- `shiftLeft` は `x=0` を即 0、それ以外は shift 量が `2^24` 以下の時だけ実行。
- `pow` は exponent が `2^24` 以下で、かつ `x.bits() * exponent <= 2^26` の時だけ実行。超える場合は native decline せず `None` で構文側の reduction に委ねる。

乗算は、片方が 32 limbs 以下でもう片方が 256 limbs 以上の場合、long operand の limbs を回して zero limb を skip する独自 schoolbook 経路を使う。`mac` は base \(2^{32}\) の output に u64 積を加え、u128 carry を扱う（`src/checker/nat.rs:75-121`）。それ以外は `BigUint` 標準乗算を使う。

---

### 10. resource と診断の再現

`Tc::tick` は `src/checker/defeq.rs:43-61` にある。

```text
steps_left == 0           → Declined(Exhausted(Work))
steps_left -= 1
stack_exhausted(floor)    → Declined(Exhausted(Stack))
1024 steps ごとに arena 上限を確認 → Declined(Exhausted(Arena))
probe 中なら probe_remaining も減らし、0 なら fail を持たない Stop
```

stack を毎 tick 確認するのは、Rejected な宣言の unchecked な型や値を type-only 推論・reduction が再帰的に辿る可能性があるためである。probe 枯渇と本物の failure を `fail: Option<Failure>` の有無で分ける設計も重要である。

`Failure` は `Rejected`, `Declined(Exhausted|Unsupported)`, `Internal` で、Rejected の exit code は 1、他は 2（`src/term/outcome.rs:19-62`）。`Stop` は semantic な false ではなく `R` chain を抜ける制御信号なので、等価判定の false と混同しない。

`memocheck` feature では cache hit の計算だけを full budget でやり直し、term inference/WHNF は `def_eq` まで含めて結果を照合する。nested cache hit は信頼し、再計算が Stop した場合は結論を出さない（`src/checker/memocheck.rs:10-45`）。これは本番の検査結果を変える経路ではなく、scope 違反 cache を見つける監査である。

---

### 11. value core / reference core との実装差

| 観点 | term core | value core | unbound 参照検査 |
|---|---|---|---|
| 対象 | 全宣言。特に Quot/Ind/Ctor/Rec の主経路 | Axiom/Def/Opaque/Thm。inductive obligations にも使われる | `check_existing` が選んだ target と依存 prefix |
| 表現 | hash-cons de Bruijn 項と明示代入 | `K::{Sort,Pi,Lam,Neu,Nat,Str}`, closure, persistent Env | unbound `Name`, `bind`, `Shared<KernelExpr>` |
| equality cache | per declaration、true のみ | value pointer key の verdict table、false も保持可能（条件付き） | kernel/session 側 |
| WHNF | 項を直接再構成、path cache | semantic value の memo、closure 適用 | kernel 側 |
| delta | hint 順、32/2048-step probe | hint 順、Regular 16384 / その他 1024 の probe budget、hot definition から派生 rule も利用 | kernel 側 |
| 引数比較 | syntactic support で未使用引数を省略 | 未使用に加え Prop 型引数の省略等も行う | kernel 側 |
| inductive | 型・constructor・recursor 仕様を再生成して照合 | `RecCheck` を batched に解く | export block を依存付きで検証。flags は扱えない |
| flags | format 3.2 を検査し reduction に反映 | term core と共通 metadata/補助 | 扱えないため `store.flagged` で fallback 禁止 |
| session | 普通は declaration ごとに `Tc`、cache は per declaration | 成功した ordinary declaration から durable State を suspend/resume | `Adapter` が `ExportSession` と変換 cache を保持 |

value conversion の入口は `src/value_checker/conv.rs:59-109,151-295`、probe budget は同 `:13-20`、proof 引数を省く `relevant` は同 `:329-370`。value WHNF は `src/value_checker/whnf.rs:35-122`、hot rule の derive/fire は同 `:124-191` にある。term core を写すだけでは value core の最適化と cache 寿命は再現できない。

逆に value core をそのまま全宣言に使う実装でも不十分で、`Session` の橋渡しによって native inductive と quotient が term core へ入り、さらに native inductive の obligation が value core へ戻る二層構造を再現する必要がある。

---

### 12. 再実装時の確認リスト

1. **term core と unbound 参照検査を別レイヤにする。** `Tc` の推論を unbound で実装したと誤解しない。
2. **可視性を `limit` で一元管理する。** block 内相互参照以外の self/forward reference を許さない。
3. **inductive block は start で一度だけ検査する。** Ctor/Rec の index では重複検査しない。
4. **full/type-only cache の非対称性を守る。** only の結果を full check に使い回さない。
5. **open-term cache key には実際の support だけを入れる。** env 全体への不用意な依存を避ける一方、let 値と local 型の区別は key に残る。
6. **probe false/cache false を非等価と混同しない。** false のあとにも delta、eta、unit-like を試す。
7. **proof irrelevance、structure eta、K はすべて型条件付きで実装する。** 特に Prop structure から data を露出しない。
8. **Nat literal を不用意に successor 展開しない。** O(1) predecessor、BigUint primitive、resource cap からの構文側への戻りを維持する。
9. **native inductive は入力 metadata を検査対象とする。** constructor 数、nested 数、flags、recursor 数、rule 順、IH を再生成して照合する。
10. **native nested 展開は outermost-first で、置換した中を再 traverse しない。** `J.all` 全員を auxiliary member に追加する。
11. **value core の rejection を黙って term core の acceptance で上書きしない。** 両者が受け入れる義務があり、accept/reject が食い違えば Internal。
12. **arena fallback は限定条件だけで発動する。** Work/Stack/Rejected で retry せず、残り steps を使い、flagged export では禁じる。
13. **nested native → reference の再判定と arena fallback を区別する。** 前者は非 flag rejection に限られ、後者とは `CheckPath` の報告も異なる。
14. **unbound 変換では closed input を保証する。** `Local` を reject し、names/universe/inductive block/literal dependencies を落とさない。
15. **resource と cache lifetime を設計の一部にする。** arena epoch、declaration reset、Adapter/RecChecker/Session の破棄条件を省略すると性能だけでなく正しさも壊れる。

## 参照カーネル：型検査・評価・定義等価性・環境・キャッシュ

### 1. 調査対象と実行系の全体像

本節では `src/kernel.rs` と `src/kernel/**` の参照カーネルを扱い、便宜上 main kernel と呼ぶ。`lib.rs` が `Environment` / `Error` をここから公開し、export loader もこの `Environment` と `InductiveBlock` を直接使う。したがって、同梱の `src/checker/**`、`src/value_checker/**`、`src/term/**` の別実装ではなく、本節では `src/syntax.rs` の `Expr` と `unbound 0.4.0` を使う系を対象とする（[lib.rs](../reference/nano-lean/src/lib.rs#L1-L24)、[Cargo.toml](../reference/nano-lean/Cargo.toml#L1-L24)、[export/check.rs](../reference/nano-lean/src/export/check.rs#L1-L13)）。

中央の状態遷移は次の順序である。

1. `Environment::{axiom,define,declare,declare_theorem}` が型の sort を求め、本体があれば期待型との conversion を検査する。
2. 本体は型検査後であっても `transparent` のときだけ `Declaration.value` に残る。opaque と theorem の違いは「定理型が Prop であることの事前検査」であり、theorem 自体は transparent に保存される。
3. `infer` / `check` / `def_eq` は、通常 `Checker.semantic == true` から closure ベースの semantic session に入る。
4. semantic session は内部補助処理のため一時的に `semantic = false` にする。このため、後述の構文木ベースの `infer_core` / `conv_core` は dead code ではなく、リテラル型確認、K/structure による中立 recursor 縮約などから実際に使われる。
5. WHNF は `Expr -> Thunk/Frame -> Value -> Expr` の順で、遅延 closure を評価して quote する。通常形 `nf` は WHNF 後に子へ再帰する。

`Checker` は宣言ごとなどに作り直す一時オブジェクトで、環境への immutable 参照、現在の宇宙変数・局所変数、構文キャッシュ、評価グラフキャッシュを持つ。`Environment` を更新する間は Rust の借用規則上、その環境を参照する `Checker` を存続させられないため、宣言追加による既存 `Checker` の古い環境を使う経路はない（[kernel.rs:186-240](../reference/nano-lean/src/kernel.rs#L186-L240)）。

### 2. 項、binder、置換、宇宙レベル

#### 2.1 `Expr` と `unbound` の責務

`Expr` は `Nat(BigUint)`, `Str`, `Var(Name<Expr>)`, `Sort`, `Const(name, levels)`, `App`, `Proj(inductive,index,source)`, `Pi`, `Lam`, `Let` の 10 種である。`Pi/Lam` は domain と `Bind<Name<Expr>, Shared<Expr>>`、`Let` は type/value/binder を持つ。`App` などの子は `Shared<Expr>` で共有する（[syntax.rs:37-52](../reference/nano-lean/src/syntax.rs#L37-L52)、[syntax.rs:42-52](../reference/nano-lean/src/syntax.rs#L42-L52)）。

`#[derive(Alpha, Subst)]` により、次は kernel 側で手書きせず `unbound` に委譲する。

- `bind` / `unbind` / `unbind_ref` による bound index と free name の相互変換
- `Binder::instantiate` による capture-avoiding instantiation
- `Expr::subst` による free-name 置換
- `aeq` による α等価（binder の表示名を無視）
- `fv`, `support`, `Name::coordinates`, `Name::index`, `Name::is_free`

`Natural` と `Level` には手書きの `Alpha` / `Subst` があり、term variable は持たず、rename・open・close・自由変数収集は何もしない。宇宙パラメータと term variable が混ざらないことがこの実装の前提である。既存テストも、binder 名の違いを `aeq` が無視することと、`subst` が自由変数を捕獲しないことを明示している（[syntax.rs:12-35](../reference/nano-lean/src/syntax.rs#L12-L35)、[level.rs:184-203](../reference/nano-lean/src/level.rs#L184-L203)、[tests/kernel.rs:17-29](../reference/nano-lean/tests/kernel.rs#L17-L29)）。

主な binder 構築補助は `Expr::{pi,lam,let_}` で、いずれも `bind(name, Shared::new(body))` を使う。生成器が free local を de Bruijn index に閉じる必要がある場合には `bind` ではなく独自の `Telescope::close` も使う（後述）。

#### 2.2 宇宙置換 `Expr::substitute_levels`

`Checker::substitute_levels` の外側キャッシュとは別に、`Expr::substitute_levels` 自体は次を行う（[syntax.rs:57-107](../reference/nano-lean/src/syntax.rs#L57-L107)）。

1. 置換がすべて `u := Param(u)` なら全体をそのまま clone して返す。
2. それ以外は、`Shared<Expr>` のアドレスをキーにしたこの呼び出し専用 DAG メモを作る。
3. `Sort` と `Const` の全 level を置換する。`Var`, `Nat`, `Str` は変更しない。
4. `App/Proj/Pi/Lam/Let` を再帰し、binder の pattern は変えず body だけ再帰する。term binder を開く必要はない。
5. 共有子は変換後も `Shared` として再利用し、元の DAG 共有を保つ。

`Level::substitute` は未割当ての `Param` を許さず `undeclared universe` にする。したがって、これは部分置換ではない。`Succ` は `succ`、`Max` は `Level::max`、`IMax` は `Level::imax` で再構築し、単純化規則も同時に適用する（[level.rs:98-108](../reference/nano-lean/src/level.rs#L98-L108)）。

#### 2.3 宇宙の正規化と等価判定

`Level` は `Nat(u32) / Param / Succ / Max / IMax`。構築時規則は次の通り（[level.rs:60-83](../reference/nano-lean/src/level.rs#L60-L83)）。

- `succ(Nat(n))` は `u32::checked_add`、それ以外はそのまま `Succ` を一段足す。超過は `universe overflow`。
- `max(a,a)=a`、自然数同士は数値の max、どちらかが 0 なら他方。
- `imax(a,0)=0`。右辺が非ゼロ `Nat` または構文的な `Succ` なら `max(a,b)`。`a==b` なら `a`。それ以外は `IMax`。

`equivalent` は単なる構文比較ではなく、次の多項式判定である（[level.rs:30-58](../reference/nano-lean/src/level.rs#L30-L58)、[level.rs:110-181](../reference/nano-lean/src/level.rs#L110-L181)）。

- `Polynomial { constant, terms: BTreeMap<param,offset> }` は本質的に `max(constant, u_i + offset_i)` を表す。`canonicalize` で constant を全 offset の最大値以上に上げる。宇宙変数は非負なので、これは余分な最小項を取り込む正規化である。
- `join` は constant と同名 param の offset を各々 max にして正規化する。`succ` は constant と全 offset を checked increment する。
- `polynomial(cases)` で `Param(u)` は、case が false なら 0、true なら offset 1、未分割なら offset 0 の項になる。
- `imax(a,b)` はまず b を変換し、b が恒等 0 なら 0、b の constant が正なら `join(a,b)`、b が 0 になり得て非ゼロにもなり得る形なら `None`。
- 構文的に同じ level は即真。両方が未分割で `Some` なら多項式が同じかだけで終了する。
- 未解決なら両辺の param 集合を列挙し、17 個以上は `Budget::UniverseComparison`。16 個以下は各 param を「0」または「fresh + 1」に割り当てる全 $2^n$ case を試す。case ごとに多項式が違えば false、いずれも同じなら true、まだ `None` なら `unresolved universe branch` エラー。

この処理には結果キャッシュはない。Sort、Const の宇宙引数、recursor の宇宙条件などは、`*equivalent(...)?` を経由するため、比較不能・予算超過と「等しくない」を区別する。

### 3. 環境と通常宣言の検査

#### 3.1 データ構造

`Declaration` は `params`, `ty`, `value: Option<Expr>`, `order`, `relevance: RefCell<Vec<(Vec<Level>, Summary)>>`。`Environment` はこれを name → `Rc<Declaration>` で持ち、さらに inductive / constructor / recursor の metadata map、検査済み quotient 名集合、export 専用 work counter を持つ（[kernel.rs:48-67](../reference/nano-lean/src/kernel.rs#L48-L67)）。

`order` は conversion の delta 展開側を決める。通常は挿入時の `declarations.len()`。export session では export index に上書きされる。`relevance` は宣言本体や型が不変なので環境 clone 間で共有してもよい、proof-irrelevance 用 summary のキャッシュである。

#### 3.2 `declare` 系の正確な順序

- `new()` は空環境。primitive は `new` 時点で自動登録されない。
- `axiom(name,ty)` は `params=[]`, `value=None`, `transparent=true` で `declare`。`define` は同じく空 params に body を付ける（[kernel.rs:70-77](../reference/nano-lean/src/kernel.rs#L70-L77)）。
- `declare` はまず quotient 予約名を拒否し、次に primitive 名・型を検査し、最後に `declare_unreserved`（[kernel.rs:79-91](../reference/nano-lean/src/kernel.rs#L79-L91)）。
- `declare_unreserved` は、①重複 declaration、② `params` を `BTreeSet` にして重複宇宙変数、③ `tc.sort(&ty)`、④ body があれば `tc.check(body,&ty)` の順。成功後のみ `insert` する。body は `value.filter(|_| transparent)` により transparent の場合だけ保持する（[kernel.rs:93-128](../reference/nano-lean/src/kernel.rs#L93-L128)）。
- `insert` は順序を現在の map 長にして `Declaration` を置くだけで、再検査しない。
- `assume_export_declaration` は重複だけ調べて `insert` する export worker 専用の仮定経路。通常の型検査、primitive / quotient 予約検査を行わない。coordinator が同 declaration を再検査するという trust boundary の内側でのみ使う（[kernel.rs:130-142](../reference/nano-lean/src/kernel.rs#L130-L142)）。
- `declare_theorem` は、別の `Checker` で `sort(ty)==Prop` を要求してから `declare(...,Some(value),true)` を呼ぶ。したがって型の sort は再検査され、body も検査される。コメントにある通り、recursor が theorem 自体を major premise の constructor として必要とする場合に備えて theorem body は unfold 可能である（[kernel.rs:157-170](../reference/nano-lean/src/kernel.rs#L157-L170)）。

#### 3.3 公開クエリと `Checker` 基本操作

- `Environment::infer`: 新しい `Checker` で `infer`。
- `check(expr,ty)`: まず `sort(ty)`、次に `check(expr,ty)`。
- `normalize`: まず `infer` で well-typedness を確認し、その後 `nf`。単なる reducer API ではない。
- `def_eq`: `semantic_def_eq`。内部で両項を型検査してから定義等価性を見る（[kernel.rs:154-184](../reference/nano-lean/src/kernel.rs#L154-L184)）。

`Checker::new` の初期値は local fuel `100_000_000`、scope 0 / next_scope 1、checking=true、semantic=true、空 caches、`definitions` は let 名→値、stack floor は現在スレッドの赤ゾーンである（[kernel.rs:204-240](../reference/nano-lean/src/kernel.rs#L204-L240)）。

- `tick` は export work counter があれば先に `checked_sub(1)`、次に local fuel を `checked_sub(1)`。どちらか尽きれば `Budget::Checking`。
- `guard` は stack pointer が floor を下回ったら `Budget::Stack`。多くの走査では「キャッシュ miss 時」だけ呼ばれる点が重要で、例えば positivity は cache hit 連続を防ぐため明示的に `guard` する。
- `local(name,ty,f)` は local を push、scope を fresh な `next_scope` に変更して `f` を実行し、Result の成否に関係なく scope と local を元に戻す。
- `decl` は `Rc` を clone して返し、未宣言は `unknown constant`。
- `level_arguments` は宇宙引数の個数を先に照合し、全値の自由 param が現在の `uparams` に含まれることを確認してから `BTreeMap` に zip する（[kernel.rs:257-300](../reference/nano-lean/src/kernel.rs#L257-L300)）。

`Checker::substitute_levels` は、空 map なら即 clone。それ以外は `(syntax_id, sorted (name,level) vec)` をキーに結果を memo する（[kernel.rs:264-277](../reference/nano-lean/src/kernel.rs#L264-L277)）。

### 4. semantic 型推論・型検査

#### 4.1 二種類の推論結果と session

`Type` は通常の `Term(Thunk)` に加え、lambda の型を効率よく扱う `Pi(Rc<InferredPi>)` を持つ。`InferredPi` は一意 ID、domain、`Body`、closed flag を持つ。`Body` は binder body の構文、capture context、適用時に body の型を推論するかを示す `infer`、非依存なら再利用する `constant` を持つ（[eval/check.rs:11-50](../reference/nano-lean/src/kernel/eval/check.rs#L11-L50)）。

`View` は `Pi(domain,Body)` または評価済み `Value`。`Session` は、Evaluator に加えて `inferred[(term_id,checking)]`、自由変数→型、対称な `equal`、type sort、summary 再帰検出、証明判定の各 map を持つ。生成時に `tc.semantic=false` にし、Drop で元へ戻す。外側の `tc.locals` を変数型 map と evaluator locals の両方に写す。session は複数 binder scope にまたがるので、別 scope の証明 Thunk を再利用しないよう `reuse_proofs=false` にする（[eval/check.rs:53-131](../reference/nano-lean/src/kernel/eval/check.rs#L53-L131)）。

`semantic_infer` は input を Thunk 化して今の `checking` で推論し `quote_type`。`semantic_sort` は推論せずに `sort` 専用手続き。`semantic_check` は actual を checking=true で推論して expected と conversion。`semantic_conv` は両方を `Type::Term` にして比較する。公開 `semantic_def_eq` は、まず両方を checking=true で推論し、型同士を `types=true` で比較してから、項同士を `types=false` で比較する（[eval/check.rs:73-107](../reference/nano-lean/src/kernel/eval/check.rs#L73-L107)）。

補助関数の責務は次の通り。

- `fresh(domain)`: fresh `Name::new("_")` を作り、変数型 map と evaluator locals の両方へ追加して、その自由変数 Thunk を返す。
- `child(expr,parent)`: 親の context を共有した子 Thunk。
- `closed_type`: `Type::Pi` は保存済み flag、Term は context がないことと構文 cache の `is_closed` の両方を見る。
- `apply_body`: `constant` があれば clone。なければ `Frame(arg,body.context)` を一つ延長して body を Thunk 化し、`infer=true` なら checking=false で body の型を推論、false なら Term を返す（[eval/check.rs:134-169](../reference/nano-lean/src/kernel/eval/check.rs#L134-L169)）。
- `view`: 既に `Type::Pi` なら何も評価しない。Term は `eval(t,unfold)` し、head が Pi なら domain と `infer=false` の Body を返す。
- `quote_type`: Term は quote、Pi は fresh 変数で body を適用して再帰し `Expr::pi` を再構築する（[eval/check.rs:172-202](../reference/nano-lean/src/kernel/eval/check.rs#L172-L202)）。

`InferredPi::drop` は非依存 Pi の `constant` が入れ子になった鎖を `Rc::try_unwrap` で反復解放する。深い矢印型の Drop 再帰を避ける最適化である（[eval/check.rs:22-33](../reference/nano-lean/src/kernel/eval/check.rs#L22-L33)）。

#### 4.2 sort と expected-type check

`sort(e,checking)` は `infer(e,checking)` して `view(type,true)` する。`View::Value` で args が空、head が `Sort(u)` の場合だけ u を返す。`Type::Pi`、引数付き Value、その他の head は `expected a type`（[eval/check.rs:204-212](../reference/nano-lean/src/kernel/eval/check.rs#L204-L212)）。

`type_sort` は `Type.id()` ごとに memo する。Term は `sort(t,false)`、専用 Pi では domain の sort、fresh 適用後の body sort を求めて `imax(domain,body)` にする。これは proof relevance や unit-like 判定で、既に推論済みの型の宇宙だけを再度たどる処理である（[eval/check.rs:214-232](../reference/nano-lean/src/kernel/eval/check.rs#L214-L232)）。

`check_type(actual,expected)` は `types=true` の conversion が true なら成功。false なら両方を quote して expected / inferred の mismatch を作る。ここでは false 以外の評価・推論エラーを mismatch に潰さない（[eval/check.rs:234-242](../reference/nano-lean/src/kernel/eval/check.rs#L234-L242)）。

#### 4.3 `infer` の memo と各 `Expr` 分岐

`infer(e,checking)` はまず `(e.id,checking)` を見る。checking=false では `(id,true)` の結果も再利用できるが、逆はしない。miss 時に `guard`、`infer_core` の先頭で `tick`、成功結果だけ保存する（[eval/check.rs:244-328](../reference/nano-lean/src/kernel/eval/check.rs#L244-L328)）。

`infer_core` の全分岐は次の通り（[eval/check.rs:257-352](../reference/nano-lean/src/kernel/eval/check.rs#L257-L352)）。

1. **Nat / Str**：それぞれ builtin `Nat` / `String` を `literal_type` で検査した結果を型とする。
2. **Sort(u)**：宇宙 param の宣言確認後 `Sort(succ u)`。
3. **Const(n,us)**：宣言を取得、個数・param scope を確認した substitution を declaration type に適用する。
4. **Var(n)**：session の自由変数型 map のみを見る。なければ `unbound variable`。
5. **Pi / Lam**：domain は親 context の子 Thunk。Pi では常に、Lam では checking のときだけ domain sort を求める。checking=false の Lam では未使用の `u=0` とする。Body は Pi なら `infer=false`、Lam なら `infer=true`。
   - Pi：fresh x で開き、body sort も checking 同じ flag で求め、結果は `Sort(imax(u,v))` の Term。
   - Lam + checking：fresh x で開いた body を必ず checking=true で検査する。その結果が closed なら `Body.constant` に保存し context を外す。戻り値は専用 `Type::Pi`。closed flag は domain closed かつ body constant の場合だけ true。
   - Lam + !checking：body は開かず検査もせず、専用 `Type::Pi` を作る。実際の適用時に `apply_body` が必要な推論を行う。
6. **App**：まず構文上の application spine を分解し、head の型を一度だけ推論する。args は結果的に左から右へ処理する。各 arg で `view(current_type,true)` が Pi でなければ `expected a function`、checking なら arg を checking=true で推論して domain と比較、最後に codomain を arg へ適用する。
7. **Let**：type/value を親 context の子にする。checking なら type sort、value 推論、期待型比較をこの順で行う。`Frame(value,parent_context)` で body を開き、body をそのまま推論する。`tc.definitions` を使わず closure 自体で zeta 置換を表す。
8. **Proj**：`projection_type` へ委譲する。

#### 4.4 projection の型推論

`projection(name,i,source)` は `Proj(name,i,Var(bound 0))` に source を一つ積んだ Frame context を与えた Thunk を作る。`projection_type` の順序は次の通り（[eval/check.rs:354-423](../reference/nano-lean/src/kernel/eval/check.rs#L354-L423)）。

1. source を現在の checking flag で推論し、source type を unfold=true で view する。`Type::Pi` なら non-inductive projection。
2. `projection_ctor` で head が同じ名前の inductive、単一 constructor、引数数が `num_params+num_indices`、field index が範囲内などを確認し、constructor の宇宙置換済み型と parameter 数を得る。
3. constructor 型へ source type の最初 `num_params` 個の実引数を順に適用する。
4. source type の sort が Prop かを `type_sort` で求める。
5. field を 0 から target index まで進める。現在の `field` は Pi でなければ `invalid projection telescope`。
6. body が現在 field に依存するかは、まず bound-support bitmap の bit 0 で判定する。深さ 4096 以上を含み bitmap を使えない場合だけ、binder を fresh name で bind/unbind して `fv` を正確に調べる。
7. source type が Prop で、今が target field、または後の target がこの field に依存するとき、field domain の sort が Prop でなければ `projection eliminates proposition into data`。依存しない先行 data field は、この検査を通過できる。
8. target field なら domain をそのまま返す。それ以前なら `Proj(name,i,source)` を codomain に適用して次へ進む。

これは単に全 field を data へ取り出せないようにするのではなく、「取り出す field 自身」と「その型が依存する先行 field」だけを検査する実装である。

### 5. 構文ベースの型推論（semantic=false の内部経路）

構文ベースの wrapper も公開 semantic wrapper と同じ `Checker::{sort,check,infer}` にあり、flag で切り替わる（[infer.rs:5-47](../reference/nano-lean/src/kernel/infer.rs#L5-L47)）。

- `sort` は推論型を WHNF し、Sort でなければ元の式と型を含む `expected a type`。
- `check` は actual infer 後 `check_type`、そこで `conv` が false なら項・期待型・推論型を含む mismatch。
- `type_of` は checking=false に一時変更して infer し、Result の成否にかかわらず元の flag を戻す。conversion 内部の型推論で全子項を再検査しないための経路である。

`infer_at` は `(syntax_id,context_key,checking)` で memo し、miss 時だけ guard、core 先頭で tick する。`context: Vec<Name<_>>` はまだ free name 化していない de Bruijn index の解決表である（[infer.rs:49-66](../reference/nano-lean/src/kernel/infer.rs#L49-L66)）。

`infer_core` は semantic 版に似るが、重要な差を含む（[infer.rs:68-160](../reference/nano-lean/src/kernel/infer.rs#L68-L160)）。

- **Var**：coordinates が `(depth,0)` なら、外部 context の `len-1-depth` の名前に写せるか試す。写せなければ元名のまま、`tc.locals` を後ろから Name 同一性で探す。
- **Sort/Const/literal**：semantic 版と同じ規則。
- **Proj**：checking なら source を一旦推論して検査する。source は `open_at` で外部 de Bruijn index を free local へ変えてから、後述の `infer_projection` に渡す。
- **Pi/Lam**：binder pattern の文字列を hint に fresh `Name::new` を作り、domain も `open_at` で開いて `local` に入れる。Pi は `Sort(imax(domain_sort,body_sort))`、Lam は `Pi(fresh,domain,inferred_body_type)` を直接構築する。
- **App**：function の型を WHNF して Pi を要求。checking なら引数型を検査し、body の loose index があればだけ `instantiate(open_at(arg))`、なければ body を clone する。
- **Let**：checking 時に type sort → value 推論 → expected 比較。fresh let 名を `definitions[name]=value` に登録して body を推論すれば、WHNF の自由変数分岐が let 値に展開できる。終了後に definition を除去し、得た body の型に `result.subst(name,value)` を適用して let 名を外へ出さない。

### 6. 遅延評価器と WHNF

#### 6.1 グラフ表現

評価器は構文を直接書き換えず、次を使う（[eval.rs:12-104](../reference/nano-lean/src/kernel/eval.rs#L12-L104)）。

- `Term`：一意 id、`Shared<Expr>`、capture 用 `Option<Rc<Frame>>`、unfold=false/true 各々の `OnceCell<Value>`、canonical ID の OnceCell。
- `Frame`：id、値 `Option<Thunk>`、親 frame。de Bruijn index 0 が最新 frame、1 がその親。
- `Closure`：expr + context。
- `ValueData`：id、WHNF の head expr、head context、application args の Thunk vec。
- `State`：term/frame/value intern、declaration instance/body、recursor rule、証明、canonical/quote/application 等の cache。

`Evaluator` は外側 Checker、State、semantic 推論用 fresh variables、既に `tc.locals` へ同期した数、元の locals/scope、証明再利用 flag を持つ。`sync_variables` が fresh local の型を quote して `tc.locals` に追加するのは、neutral recursor の K/structure 判定で構文ベースの `type_of` / `conv` を使うためである（[eval.rs:53-170](../reference/nano-lean/src/kernel/eval.rs#L53-L170)）。

#### 6.2 `Evaluator` 状態の再利用条件

`Evaluator::new` は `tc.evaluation` を take するが、保存された scope と現在 scope が違う、`tc.locals` が非空、`definitions` が非空のいずれかなら全 State を破棄する。これは local の proof や free name が syntax cache から escape するのを防ぐ条件である。`reuse_proofs` は元の `tc.semantic` から初期化するが、semantic Session は直後に false にする（[eval.rs:137-160](../reference/nano-lean/src/kernel/eval.rs#L137-L160)、[eval/check.rs:110-131](../reference/nano-lean/src/kernel/eval/check.rs#L110-L131)）。

Drop では必ず locals を切り詰め scope を戻す。さらに、今回の evaluator variables が空、`tc.locals` と `definitions` が空、`next_term<8192`, `next_frame<16384`, 新旧 application 合計 `<8192`, quoted `<8192` の全条件を満たすときだけ State を Checker に戻す。大きな一時グラフや local を含む cache は次の操作へ残さない（[eval.rs:120-134](../reference/nano-lean/src/kernel/eval.rs#L120-L134)）。

#### 6.3 Thunk / Frame / Value の intern と cache key

`term_at` は Shared pointer から構文 ID を取り、`term_with_id` は次の順で Thunk を共有する（[eval.rs:172-266](../reference/nano-lean/src/kernel/eval.rs#L172-L266)）。

1. quote_depth=0 で式が `(depth,0)` の bound Var なら、対応する frame 値を即返す。これは自明な環境 lookup の Term 化を避ける。
2. 式に loose bound variable がなければ context を落とす。
3. dependency key を作る。
   - quote_depth>0：`[usize::MAX, frame_id_or_0, quote_depth]`。
   - bound support が使え、set bit が 64 個以下：参照される各 depth の frame 値の `Thunk::key()` を depth 昇順に入れる。frame がなければ `usize::MAX`。
   - それ以外：`[usize::MAX, frame_id_or_0]` として、巨大 dependency vector を避ける。
4. context がなければ `closed[syntax_id]`、次に `nodes[(syntax_id,dependencies)]`、旧世代 `old_nodes` を検索する。旧世代 hit は新世代へ昇格する。
5. 新規確保時、`nodes.len()>=262_144` なら現行を丸ごと旧世代へ移してから新 map を始める。Term ID は単調増加で、canonical ID はまだ設定しない。

`Thunk::key()` は canonical があればその ID、なければ term ID。`Frame` は parent がないか parent の parent がない浅い延長だけ `(value.id,parent_id)` で Weak intern し、深い延長は共有コストを避けて一意にする。map が 16,384 以上なら clear する（[eval.rs:268-297](../reference/nano-lean/src/kernel/eval.rs#L268-L297)）。

`Value` は args が 64 個以下のときだけ intern 対象で、head の構文 ID・head context・全 arg の term ID を key にする。head が loose を持たなければ context を落とす。Weak entry なので生存グラフだけを共有し、dead graph を cache が保持しない。これも 16,384 で clear（[eval.rs:299-334](../reference/nano-lean/src/kernel/eval.rs#L299-L334)）。

`apply(f,a)` は、function frame → argument frame の順に親を持つ context で `Var(bound 1) $ Var(bound 0)` を作る。つまり application の評価要求を小さな抽象 closure として表し、すぐに App 構文木を膨らませない（[eval.rs:336-343](../reference/nano-lean/src/kernel/eval.rs#L336-L343)）。

#### 6.4 beta 時の証明共有

`proposition(domain)` は domain の構文 application spine を剝がして head Const の arity を数え、cached `proposition_heads[name]` が `Some(arity)` かを見る。未登録なら declaration type の最上位 Pi 数を数え、body が構文的に `Sort(0)` ならその arity を記録する（[eval.rs:345-378](../reference/nano-lean/src/kernel/eval.rs#L345-L378)）。

`reuse_proofs=true` の beta では domain がこの意味で完全適用された proposition なら、`proofs[domain.id]` の最初の実引数を canonical proof として使う。ただし canonical proof が `active` にあれば自己参照を避けて今回の引数を使う。コメントの不変条件は「まったく同じ instantiate 済み命題では proof irrelevance により合法」である（[eval/reduce.rs:74-98](../reference/nano-lean/src/kernel/eval/reduce.rs#L74-L98)）。

#### 6.5 `eval` と application reduction cache

`eval(term,unfold)` は `normal[unfold]` を先に見る。miss では term ID を active set に入れて `guard -> steps`、新規に追加した場合は終了時に外す。成功後、結果が context/args のない Nat か Const なら、その head だけの closed Thunk を作って元 term の canonical ID に設定する。そして normal cell に保存する（[eval/reduce.rs:26-44](../reference/nano-lean/src/kernel/eval/reduce.rs#L26-L44)）。

`steps` は Const head と当時の spine を最大 256 件 visited として集め、最終 Value を各 `(head_syntax_id, args.map(Thunk::key), unfold)` に記録する。application map が 524,288 件以上なら現行を旧世代に入れ替える。256 を超える途中経過は記録しない（[eval/reduce.rs:1-56](../reference/nano-lean/src/kernel/eval/reduce.rs#L1-L56)）。

#### 6.6 `steps_core` のループと全 reduction 規則

`current: Closure` と、逆順の `pending` args を持ち、毎周 `tick` する。以下はソースの分岐順そのままである（[eval/reduce.rs:58-328](../reference/nano-lean/src/kernel/eval/reduce.rs#L58-L328)）。

1. **App**：arg を現在 context の Thunk として pending に push し、function へ進む。よって `(f a b)` の pending は `[a,b]`、直近の arg は b。
2. **Lam + pending 非空**：pending 末尾を beta 適用する。必要なら証明を共有し、`Frame(arg,current.context)` を足して body へ進む。余る pending はそのまま保持する。
3. **Let**：type は評価せず、value Thunk を frame に積んで body へ進む、すなわち zeta。
4. **Var**：`(depth,0)` なら context frame を探す。そうでない free name は `tc.definitions` を探す。解決できた場合、その値を今と同じ unfold mode で eval し、値の args を外側 pending の前へ連結して head/context から続行する。未解決 bound/free Var は neutral のまま。
5. **Proj**：source は外側の unfold flag に関係なく `unfold=true` で eval する。
   - head が指定 inductive の constructor、index が範囲内、args がちょうど `num_params+num_fields` なら対応 field を current にする。
   - 失敗時は source を quote する。String literal なら `String.ofList` へ展開して `tc.whnf` し、もう一度構文 spine から同じ constructor 判定を行う。
   - 還元できなければ `Proj(name,index,quoted_source)` を新しい neutral head にし、pending を外側 args として返す。
6. **Const**：まず現行・旧 application cache を `(const_syntax_id,pending canonical keys,unfold)` で調べ、旧 hit は現行へ昇格する。visited に記録してから、head ID ごとに declaration + universe substitution の `Instance` を memo する。
7. **Nat primitives**：宇宙引数なし、primitive arity が現在の pending 全体と一致するときだけ試す。全引数を左から `unfold=true` で評価し、引数なし `Nat.zero` を Nat 0 literal、Nat literal はそのまま受け付ける。一つでも数値でなければ残りの arg の数値化はせず primitive を中断する。全て数値で `reduce_primitive` が値を返せば current をその結果に、pending を空にして続行する。
8. **delta**：`unfold && declaration.value.is_some()` のときだけ、head ID ごとに宇宙置換済み body を memo して body へ進む。pending は保持する。
9. **recursor iota**：`pending.len() > major_pos` かつ rule が一つ以上のときのみ major を触る。ここで `major_pos = num_params + num_motives + num_minors + num_indices`。
   - `rec.k` なら、まず fresh evaluator variables を同期し、全 args を quote して `reduce_neutral_recursor` を試す。K は major の証明本体を評価せず major の型を比較するため、通常 iota より先に実行する。
   - major を `unfold=true` で eval し、canonical ID 更新を反映した application key で cache を再検索する。
   - major Nat は `Nat.zero` または `Nat.succ (n-1)` の Value に、String は list/constructor 展開して評価した Value に変える。
   - constructor head に一致する rule があり、args がちょうど `ctor.num_params + rule.num_fields` なら、新しい rule 引数列を `rec prefix (params,motives,minors) + constructor fields (param を除く) + major の後ろの余剰 args` とする。rule RHS は `(head_id,rule_index)` で宇宙置換結果を memo する。index と major 自体は RHS へ渡さない。
   - direct iota ができなければ、全 args を quote して `reduce_neutral_recursor` をもう一度試す。structure eta、および最初の試行で未解決だった K がここでも働く。
10. **Quot.lift / Quot.ind**：`pending.len()>major` のとき major を `unfold=true` で eval する。major が正確に 3 引数の `Quot.mk` なら、eliminator の function 引数を current にし、major までの引数を pending から落ちて、最後に `Quot.mk` の代表元を新しい beta 引数として push する。
11. **neutral**：どの規則でも進まなければ `Value(current_expr,current.context,pending.reverse)` を返す。

ゆえに `unfold=false` は transparent definition の delta だけを止めるのであって、beta/zeta/projection/primitive/recursor/quotient reduction は止めない。また recursor・primitive の内部では必要に応じて unfold=true の強制評価が起こる。

### 7. quote と全正規化

#### 7.1 `quote`
`quote_value` は Value head を Thunk にして quote し、args の quote を順に `Expr::app` で付ける。`quote(term,depth)` は明示的な `Visit/Finish` work stack と結果 `Vec<Expr>` で反復再構築する（[eval/quote.rs:5-154](../reference/nano-lean/src/kernel/eval/quote.rs#L5-L154)）。

処理順は次の通り。

1. term のどちらかの normal cell が、context/args のない Nat または Str なら、その literal を即返す。評価済み算術を巨大 successor 構文へ戻さないためであり、quote の時点で新たな評価はしない。
2. context がなければ元の `Expr` をそのまま返す。
3. `(term.id,depth)` の quoted cache を見る。
4. bound Var で `d>=depth` なら `rest=d-depth` として frame をたどる。対応 frame の slot 0 があれば、その値を depth 0 で quote する。frame が尽きれば `Var(bound(depth+rest,slot))` に調整する。
5. App/Proj は子を処理。Pi/Lam は domain を同じ depth、binder body を同じ context の depth+1 で処理し、元 pattern で再び bind する。Let は type/value が同じ depth、body が depth+1。
6. 即値と再構築結果を `(term.id,depth)` に保存する。

`depth` によって結果が違うため、term ID だけでは cache しない。また `term_with_id` でも quote_depth>0 の依存 key に depth を含める。反復 quote と後述の反復 Drop は、深い proof closure の stack overflow を避けるための対になった最適化である。

#### 7.2 `nf`
`Checker.nf` はまず `whnf(e)`（unfold=true）して、head の種類で次を行う（[conv.rs:5-36](../reference/nano-lean/src/kernel/conv.rs#L5-L36)）。

- Pi/Lam：domain を nf、binder を unbind して正規化済み domain を local 型として body を nf、その Pi/Lam を再構築。
- App：function と argument をそれぞれ nf。
- Proj：source を nf。
- その他の head はそのまま返す。

したがって弱頭正規形とは違い、binder 内と application 引数も再帰する。ただし新たな η展開を出力へ適用する規則はない。ηは conversion の比較規則である。公開 `normalize` はこの前に `infer` を行う。

#### 7.3 深いグラフの反復解放
`Term`, `Frame`, `ValueData` の Drop は自分の edge を `Vec<Edge>` に detach し、`Rc::try_unwrap` で一意所有になったものだけを work list へ広げる。共有ノードはその場で再帰 Drop せず参照カウントを減らすに留める（[eval/release.rs:1-76](../reference/nano-lean/src/kernel/eval/release.rs#L1-L76)）。これは論理意味を変えないが、大きな closure graph の再現実装では必須の実装戦略である。

### 8. semantic 定義等価性

#### 8.1 比較 cache と proof irrelevance の先頭分岐

`Session::conv(a,b,types)` は Type ID が同じなら即真。対称 key `(min_id,max_id,types)` で真偽両方を memo し、miss 時だけ guard、`conv_core` の成功結果を保存する。`types` は「型を比較中」で、proof irrelevance・unit-like・structure eta を抑止するモードである（[eval/check/conv.rs:6-20](../reference/nano-lean/src/kernel/eval/check/conv.rs#L6-L20)）。

`conv_core` は最初に probe fuel があれば 1 減らし、0 からの減算なら `ProbeExhausted`。続いて tick する。以下は分岐順である（[eval/check/conv.rs:22-125](../reference/nano-lean/src/kernel/eval/check/conv.rs#L22-L125)）。

1. `types=false` で両方 Term なら左項の `known_proof` を調べる。`Some(false)`（確実に data）以外なら左の型を checking=false で推論し、cached 証明判定または `type_sort(type)==Prop` で証明かを確かめる。証明なら右の型も推論し、**項の構造は比較せず型同士のみ** `types=true` で比較して返す。
2. 両辺を `view(...,false)`、つまり delta を止めた WHNF で見る。専用 `Type::Pi` は evaluate しない。
3. 両方 Pi：domain を `types=true` で比較し、false なら即 false。左 domain の fresh x を両 body に適用し、codomain も `types=true` で比較する。
4. 両方 Value：`congruent` が true なら即 true。false でも最終否定にはせず delta や ηに進む。
5. `delta` を両辺に試す。head が value を持つ Const なら宇宙置換 body に現在の全 args を再適用する。両方展開可能なら `order` が大きい方だけを展開し、等しければ両方、片方だけならその片方を展開して再帰する。これは新しい宣言ほど表示上層であると仮定した eager unfolding heuristic である。
6. この後は両方 Value、かつ元が両方 Term でなければ false。
7. Nat literal：右・左の順に `nat_eq` を試す。
8. String literal：`string_constructor` で `String.ofList` へ展開し、反対側と再帰比較する。
9. 左 head が Lam：右の型を unfold=true で Pi にでき、domain が等しければ fresh x について lambda body と `rhs x` を比較する。右が Pi 型でなければこの枝は即確定せず後続を見る。
10. 右 head が Lam：左右を入れ替えて同じ関数 ηを行う。
11. `types=false` で、左の型が field 0 の structure なら右の型を推論し、型の等価だけを返す（unit-like の全項等価）。
12. `types=false` で `eta(a,b,bv)` または `eta(b,a,av)` が成功すれば true。
13. 上記すべてを通ったら false。

#### 8.2 `congruent`：head + spine の高速比較

`congruent` は同じ Value ID、次に同じ args 数を要求する（違っても最終的な不等号ではない）。head の対応規則は（[eval/check/conv.rs:127-202](../reference/nano-lean/src/kernel/eval/check/conv.rs#L127-L202)）：

- Sort：宇宙 equivalent
- Nat/Str/Var：値または Name が同じ
- Const：同名・宇宙数一致・各 level equivalent
- Proj：inductive と index が同じで、両 context の source Thunk を再比較
- Lam：domain 比較、fresh x で body 比較
- それ以外の head は false。Pi は `View::Pi` で先に扱う。

head が同じでも全 args を直ちに比較せず、まず左 head Const の `Summary` を取る。`summary.proof_argument(i)` の引数は proof irrelevance で比較を skip する。それ以外の arg は左右を `types=false` で再帰比較する。

さらに左 head が本体を持つ declaration なら、現在未設定の場合に限り、その引数比較だけ `probe_fuel=2048` にする。`ProbeExhausted` は `congruent` 内で「この高速経路では判定不能」として false を返し、delta による別経路を試せるようにする。設定した側だけ probe flag を None に戻す。他の Error はそのまま返す。失敗した内側 `conv` は Error を equal cache に保存しない。これは「ProbeExhausted を最終的な不等号として cache する」ための処理ではない。

#### 8.3 Nat と structure η

`nat_eq(n,value)` はループで、Nat literal 同士は args 空・数値一致、宇宙なし `Nat.zero` は n=0、宇宙なし一引数 `Nat.succ` は n>0 のとき n を 1 減らして predecessor を unfold=true で eval する。巨大 successor 構文を新たに構築せず比較できる（[eval/check/conv.rs:223-244](../reference/nano-lean/src/kernel/eval/check/conv.rs#L223-L244)）。

`eta(a,b,bv)` は、bv が完全適用された単一 constructor structure でなければ false。a と b の型が等しいことを確認し、全 field について `Proj(inductive,i,a)` と constructor field を比較する。呼び出し側が逆方向も試すので対称である（[eval/check/conv.rs:246-271](../reference/nano-lean/src/kernel/eval/check/conv.rs#L246-L271)）。

structure の定義は、non-recursive、indices=0、constructor 1 個という metadata 条件であり、必ずしも field 0 ではない。field 0 は別に unit-like として扱う（[inductive/reduce.rs:150-165](../reference/nano-lean/src/kernel/inductive/reduce.rs#L150-L165)）。

#### 8.4 proof relevance `Summary`

`Summary` は `proofs`, `proof_results`, `data_results` の各 64 bit。引数や部分適用 arity が 64 以上なら未知として扱う（[eval/relevance.rs:1-46](../reference/nano-lean/src/kernel/eval/relevance.rs#L1-L46)）。

`summary(name,levels)` の流れ（[eval/check/summary.rs:5-29](../reference/nano-lean/src/kernel/eval/check/summary.rs#L5-L29)）：

1. declaration と宇宙引数を確認する。
2. declaration の relevance Vec を、構文的に同じ `Vec<Level>` で検索する。
3. 同一 `(name,levels)` の計算を再帰検出したら、再帰中だけ default Summary（何も skip しない）を返す。
4. 計算後に declaration 所有の Vec に保存するので、session rollback で stale entry が残らない。16 件で clear してから push する。

`compute_summary` は Const head を推論して型を unfold=true でたどり、最大 64 個の Pi domain について sort==Prop なら proofs bit を立てる。fresh x で codomain を進め、結果の `type_sort` から現在 arity の result を記録する。その後 domain を逆順に `imax(domain,result)` し、0 個から全 arity までの部分適用ごとの result を計算する（[eval/check/summary.rs:31-63](../reference/nano-lean/src/kernel/eval/check/summary.rs#L31-L63)）。

`set_result` は Prop なら proof_results、「すべての宇宙代入で正」と分かるなら data_results。正と判定する構文規則 `positive` は、正の Nat、任意の Succ、Max のどちらかが正、IMax の右が正、で、Param は false。`u+1` は正だが任意の Paramu は 0 に instantiate され得るので「確実に data」とはしない。

`known_proof(term)` は term ID の `Option<bool>` を session cache する。構文 spine の head が Const なら Summary の arity 結果、arity 0 の Sort/Pi/Nat/Str は確実に data、その他は未知。map が 16,384 で clear される（[eval/check/summary.rs:65-86](../reference/nano-lean/src/kernel/eval/check/summary.rs#L65-L86)）。

### 9. 構文ベース conversion と projection 補助

semantic=false では `Checker::conv` が `semantic_conv` に入らず、次の別経路になる（[conv.rs:38-60](../reference/nano-lean/src/kernel/conv.rs#L38-L60)）。

- 構文 ID が同じなら true。
- 両辺の `scope`（loose を含む式だけ現在 scope、その他は 0）の max を key に入れ、対称 `(min_id,max_id,scope)` で真偽を cache する。

`conv_core` の順序（[conv.rs:62-203](../reference/nano-lean/src/kernel/conv.rs#L62-L203)）：

1. 両方 Sort なら宇宙 equivalent で即返す。
2. 左項の型、その型の型を求めて proof かを見る。proof なら右の型との conversion だけを返す。
3. 同種の Pi/Pi または Lam/Lam は domain が等しければ、左 binder の fresh name を右 body に instantiate して body 比較する。成功なら即 true、失敗しても reduction を続ける。
4. 両方 App は spine の head 構文 ID と arity が同じなら対応 args を比較し、全て等しければ即 true。
5. 両辺を `whnf_mode(...,false)` し、構文 ID が同じなら true。
6. semantic 版と同じ declaration order の delta 規則。
7. Nat/Nat、Str/Str は値比較。片方 Nat なら `nat_literal_eq`、片方 Str なら constructor 展開して再帰。
8. WHNF 後の左型を再計算し、Prop または unit-like なら右の型との等価だけを返す。
9. structure ηを両方向に試す。
10. 最後の構造分岐は、同じ Proj、Sort、同名同宇宙数 Const、同種 Pi/Lam、App(function→argument の順)、Lam 対非 Lam の関数 η、逆方向 Lam の順。どれも合わなければ false。

構文ベース `delta` は構文 spine から Const を見つけて宇宙置換 body に args を再適用し、`(declaration.order,expr)` を返す。`is_prop(ty)` は `type_of(ty)` してその WHNF sort が 0 かを見る（[conv.rs:62-78](../reference/nano-lean/src/kernel/conv.rs#L62-L78)）。

構文ベース `infer_projection` は、semantic 版と同じ `projection_ctor` と Prop 制限を使うが、source 型を構文 spine に分解して constructor parameters を直接 `instantiate` する。先行 field では毎回 binder を開いて `fv` で依存を調べ、必要なら前の projection を後続型へ代入する（[inductive/reduce.rs:168-235](../reference/nano-lean/src/kernel/inductive/reduce.rs#L168-L235)）。

### 10. 構文 ID、binder 開放、scope-correct な cache

#### 10.1 構文の hash-consing と付随 metadata

`Cache::id` は構文ごとの `Key` を hash-cons する。重要なのは Pi/Lam/Let の key が domain/value と **binder body のみ**で、binder pattern 名を含めないこと。よって α等価な項は同じ構文 ID になる。free `Name` は key に残るので、自由変数の参照名同士は区別する（[cache.rs:42-94](../reference/nano-lean/src/kernel/cache.rs#L42-L94)、[cache.rs:93-167](../reference/nano-lean/src/kernel/cache.rs#L93-L167)）。

各 ID と同時に次を計算する。

- `open`：free name を含むか。子の OR。
- `loose`：その式の外に出る de Bruijn index の最大深さ。binder body では 1 を引き、0 は captured になって None になる。Let の type/value はそのまま、body だけ 1 を引く。
- `bound_support`：depth 0..4095 の出現 bitset。Pi/Lam/Let body では全 bit を 1 つ浅く shift し、word 63→64 の境も前の word へ移す。最初の 64 bit は inline、必要時だけ boxed words にする。
- `wide`：depth 4096 以上があれば true。binder で捕捉された可能性があっても保守的に子から OR する。

`bound_support` は wide なら None。`is_closed` は free name も loose index もないこと。`shared` は pointer→ID を別に持ち、値として `Shared` も保持して allocator address の再利用による stale ID を防ぐ。262,144 件でこの pointer map を clear すると strong reference も落ち、構文 Key map は保持する（[cache.rs:1-40](../reference/nano-lean/src/kernel/cache.rs#L1-L40)、[cache.rs:79-91](../reference/nano-lean/src/kernel/cache.rs#L79-L91)）。

#### 10.2 `open_at`
`open_at(e,context,depth,scope)` は、式中の生 de Bruijn index を現在の free local Name へ変換する。context が空、または loose がない／全 index が `depth` より浅ければ元の式を返す。それ以外を `(id,depth,scope)` で memo する（[cache.rs:187-241](../reference/nano-lean/src/kernel/cache.rs#L187-L241)）。

`Var(d,0)` で `d>=depth` かつ `d-depth<context.len` なら、`context[len-1-(d-depth)]` に置換する。App/Proj は再帰、Pi/Lam/Let の body は depth+1 で再帰して同じ pattern で bind する。scope を key に含めるのは、同じ構文 ID と depth でも別の local 文脈への開放結果を共有しないためである。

#### 10.3 `context_key` と従来 cache の key
`context_key` は、式が実際に参照する depth だけを見て、対応する context Name の内部 index を列挙する。文脈が足りない所は `usize::MAX`。wide かつ loose なら bitmap だけでは不十分なので `[MAX,scope]` を追加して、現在 scope ごとに切り替える。この Vec 自体も整数 ID に intern する（[cache.rs:243-264](../reference/nano-lean/src/kernel/cache.rs#L243-L264)）。

`scope(id,scope)` は loose index があれば現在 scope、なければ 0。free name は globally fresh なので、local 文脈を延長しても自由変数だけの式の型は変わらないという不変条件を使う（[cache.rs:266-270](../reference/nano-lean/src/kernel/cache.rs#L266-L270)）。

これらにより、従来経路の主 cache は次の key になる。

| cache | key | 備考 |
|---|---|---|
| `universes` | `(syntax_id, BTreeMap 順の level substitution Vec)` | `Checker::substitute_levels` |
| `inferred` | `(syntax_id, context_key, checking)` | 構文ベース `infer_at` |
| `reduced` | `(syntax_id, scope_if_loose, unfold)` | `whnf_mode` |
| `equal` | `(min_id,max_id,max_scope)` | 対称 conversion、binder 名非依存 |
| semantic `inferred` | `(term_graph_id,checking)` | session 限定。checking=true 結果は false にも流用可 |
| semantic `equal` | `(min_type_id,max_type_id,types)` | session 限定。context は graph ID が捕捉 |
| evaluator `normal` | Term 内の `[OnceCell;2]` | unfold ごと、closure instance ごと |
| evaluator `applications` | `(head_syntax_id,args canonical IDs,unfold)` | visited Const spine の最終 Value |
| `quoted` | `(term_id,quote_depth)` | context の代入を深さ込みで固定 |
| `instances/bodies/rules` | head syntax ID / `(head,rule_index)` | 宇宙置換の繰り返しを回避 |
| declaration `relevance` | `(name から得た levels Vec)` | `Rc<Declaration>` 所有、16 件で clear |

### 11. inductive block の検査と生成

#### 11.1 metadata と基本補助

`InductiveType`, `Constructor`, `Recursor`, `RecursorRule` は export 内の metadata と照合するため、型だけでなく constructor 順、parameter/index/motive/minor/field 数、再帰・K flag まで保持する（[inductive.rs:10-62](../reference/nano-lean/src/kernel/inductive.rs#L10-L62)）。

基礎関数：

- `spine` は左結合 App を head と左から順の args に分解する。
- `occurs` は指定した inductive 名の Const を探す。Shared pointer の visited set で DAG を一度だけ走査する。
- `apply`, `pis`, `lambdas` は fold で構築する。
- `append_name` は、`name` が JSON string array として parse できれば要素を一つ追加して JSON へ戻し、そうでなければ `name.suffix`。recursor 名も auxiliary 名もこの規則（[inductive.rs:225-266](../reference/nano-lean/src/kernel/inductive.rs#L225-L266)）。

`Telescope` は生成済み recursor で free local を正しく閉じるための共有 pass である。`position[name.index]=local位置`、`memo[(shared_ptr,k,d)]`、各 local までを開けた `domains` を持つ。`close(e,k,d)` で local i（i<k）を `bound(d+k-1-i)` にする。d は途中の既存 binder 深さ、k は現在閉じる prefix 長である。変更がなければ元の Shared を返し、変更があるノードだけ再構築する。`new` は各 j について domain を close(j,0) して計算し、`pis/lambdas` は body を close(len,0) してから全 domain を逆順に bind する（[inductive.rs:130-223](../reference/nano-lean/src/kernel/inductive.rs#L130-L223)）。

#### 11.2 declaration の全体順と rollback

`declare_inductive` は `build_inductive` を呼び、失敗したら `added` の全名を declarations / inductives / constructors / recursors のすべてから削除する。成功時だけ metadata map を追加する（[inductive.rs:319-397](../reference/nano-lean/src/kernel/inductive.rs#L319-L397)）。

`expected_inductive` の順序：

1. 空 block を拒否し、実際の type/ctor/recursor 名の block 内重複と既存宣言との重複を一括予約検査。
2. type/ctor の名前・宇宙数・型が primitive signature と衝突しないか照合。
3. `NestedExpansion::new` で nested occurrence を auxiliary family へ展開。
4. nested がある場合、特化前の type を sort、一時宣言してから constructor を全て sort する。未使用の container parameter に消える ill-typed argument まで原形状で検査するためである。検査後に一時宣言を削除。
5. expanded block に `generate_inductive` を適用し、生成結果を `restore` で原形状へ戻す。
6. nested なら生成時の一時 auxiliary declaration を削除し、復元後の original types / constructors / recursors だけを再挿入する。

`insert_generated` は重複と quotient 予約名だけを見て `value=None` の Declaration を追加し、名前を `added` に記録する。型検査は生成ステップが済ませる。`complete_inductive` は環境を clone して期待ブロックを返す（[inductive.rs:339-440](../reference/nano-lean/src/kernel/inductive.rs#L339-L440)）。

#### 11.3 family の型・constructor・positivity

`generate_inductive` は、type と ctor 名の予約、先頭 type の宇宙 params の重複検査から始まる。`Family.levels` は先頭 params の `Level::Param`、以下の順で進む（[inductive/generate.rs:365-408](../reference/nano-lean/src/kernel/inductive/generate.rs#L365-L408)）。

1. **`check_types`**：全 mutual type が先頭と同じ params、num_params、all を持つか確認し、各 type を sort する。先頭は `open_params` で family params を作り、以降は `consume_params` で各 domain の定義等価性を比較して同じ family local を適用する。残余を `telescope` して index 数を照合し、最後が Sort、家族全員の result universe が equivalent であることを要求する（[inductive/generate.rs:74-114](../reference/nano-lean/src/kernel/inductive/generate.rs#L74-L114)）。
2. **type を一時挿入**して constructor 型の検査で再帰 family を解決できるようにする。
3. **`constructor_shapes`** は type の列挙順→`t.constructors` の順を正準順とし、serialized constructors は名前検索する。owner, cidx, universe params, num_params を照合し、constructor type sort → parameter 照合 → fields telescope → field 数照合の順で検査する（[inductive/generate.rs:116-174](../reference/nano-lean/src/kernel/inductive/generate.rs#L116-L174)）。
4. 各 field の sort を取り、inductive result が Prop の場合はそのまま許可し、それ以外は `max(field_level,result_level)==result_level` を要求する。
5. 各 field を positivity 検査する。field に family 名が出れば block 全体の recursive=true、かつ元 field 型が構文的に Pi なら reflexive=true にする。
6. constructor return は `Family.application` でなければならない：head が同 mutual family、宇宙リストが `Family.levels` と構文一致、args が params+indices に完全適用、parameters が家族 local と `aeq`、index に family 名を含まない。さらに return owner が現在 type と一致する。
7. 全 shapes 数が入力 constructor 数と同じでなければ extraneous constructor。

`Family.positive` はキャッシュされる WHNF だけで無限再帰しないよう、毎回最初に `guard` する。WHNF 後に family occurrence がなければ受理。Pi の場合、domain に family 名があれば `negative inductive occurrence` とし、fresh local で body を開いて再帰する。末尾は `Family.application` の形だけを許し、その他の recursive occurrence（例えば family を関数の結果以外に置く形）は `invalid recursive inductive occurrence`（[inductive/generate.rs:18-63](../reference/nano-lean/src/kernel/inductive/generate.rs#L18-L63)）。

`recursive_field` は field type を telescope して result が `Family.application` なら `(function_args,target_family,index_args)` を返す。後で higher-order recursive field に対応する IH を作るのに使う。

#### 11.4 elimination の決定

`elimination` は次で large elimination と K を決める（[inductive/generate.rs:176-222](../reference/nano-lean/src/kernel/inductive/generate.rs#L176-L222)、[inductive/elim.rs:14-35](../reference/nano-lean/src/kernel/inductive/elim.rs#L14-L35)）。

- result universe の全宇宙変数を 0 に置換しても非ゼロなら definitely positive で、必ず large elimination=true。
- それ以外で mutual type 数>1 または constructor 数>1 なら large=false。
- constructor 0 個なら large=true（empty eliminator）。
- 単一 type・単一 constructor で未決なら singleton 判定：非 Prop field は、その field local と `aeq` な return index が存在する場合に限り許す。全 field について確認する。
- K は result=Prop、type 数 1、constructor 数ちょうど 1、その constructor の field 数 0 のときだけ true。

large なら elimination universe 名 `_rec.u` を用意し、既存 param と衝突する間 `_` を追加して params の **先頭**に挿入する。target level はその Param、非 large なら 0。

#### 11.5 recursor と computation rule の生成

`recursors` は elimination params を現在の宇宙文脈へ加えてから、次を組み立てる（[inductive/generate.rs:224-313](../reference/nano-lean/src/kernel/inductive/generate.rs#L224-L313)）。

1. 各 type について `major : T params indices` を fresh local にし、motive 型を `∀indices, ∀major, Sort(elim_level)` にする。motive も fresh local に追加する。
2. 各 constructor shape の minor premise を作る。`minor_premise` は `ctor = C params fields`、conclusion は owner motive を `indices ctor` に適用したもの。各 recursive field には `∀xs, motive target index_args (field xs)` の IH を一つだけ、field の出現順に追加する。最終形は `∀fields, ∀ihs, conclusion`（[inductive/generate.rs:315-339](../reference/nano-lean/src/kernel/inductive/generate.rs#L315-L339)）。
3. recursor の共通 prefix を `params + motives + minors` とする。**全 mutual family の motives と、type 横断の全 constructor の minors** を持つ。
4. 各 owner recursor の結果は `motive[owner] indices[owner] major[owner]`、末尾 telescope は `indices + major`。
5. owner に属する各 constructor の rule を作る。recursive field には、`λxs. Rec[target] prefix index_args (field xs)` の IH を生成する。recursor 名は target family のもので、全 elimination levels を渡す。RHS は `minor fields ihs` を適用した式。
6. rule RHS は `Telescope` で共通 prefix を閉じたうえで `λfields` を外側に持つ。したがって reduction 時に index と major の代わりへ field と IH を渡せる。
7. recursor 型は `∀params,motives,minors,∀indices,major,motive indices major`。metadata の `num_minors` は owner の ctor だけでなく全 shapes 数。rule は owner のものだけ持つ。

最後に constructor と recursor を宣言へ挿入し、返す types に recursive/reflexive metadata を設定する。constructor 自体は入力のものを clone して返す。

### 12. nested inductive の展開と復元

nested の処理は単なる syntactic sugar ではなく、positivity・recursor 生成を通常の mutual inductive へ帰着させる前後変換である（[nested.rs:1-23](../reference/nano-lean/src/kernel/inductive/nested.rs#L1-L23)）。

#### 12.1 discovery / specialization の順序

`NestedExpansion::new`（[nested.rs:144-223](../reference/nano-lean/src/kernel/inductive/nested.rs#L144-L223)）：

1. 先頭 original type から `num_params` 個の Pi を構文的に開き、fresh `parameter` locals を作る。
2. original block を clone し、original type/ctor 数を保存して `block.recursors` を空にする。
3. constructors を各 original type の `constructors` リスト順に並べ替え、欠落・余分を拒否する。auxiliary recursor/rule の順序が serialized vector 順に左右されないようにするためである。
4. 全名を reserved set に入れ、全体共通の expansion fuel を 100,000、auxiliary 名 counter を 0、constructor cursor を 0 にする。
5. `cursor < block.constructors.len()` の間、新たに追加された auxiliary ctor も含めて処理する。各 constructor から原 family params を取り、本体を `rewrite` してから params の Pi を再装着する。
6. rewrite の各訪問で fuel を 1 消費する。現在の family 名を含まない部分式は callback がそのまま返し、無関係な DAG sharing を保つ。family occurrence がある所だけ `replace_nested` を試す。
7. 最後に全 aux を含む名前で各 `all` を更新し、`num_nested=auxiliaries.len()` にする。

`rewrite` は App/Proj を再帰し、Pi/Lam/Let は binder を `unbind_ref` して body を再帰してから元 construct を再構築する。内側 binder の自由 local が外側 parameter として扱われないようにする重要な操作である（[nested.rs:44-77](../reference/nano-lean/src/kernel/inductive/nested.rs#L44-L77)）。

#### 12.2 `replace_nested`
対象 head が既存環境の inductive で、少なくとも container parameter 数の args を持ち、parameters のどれかに現在 family が現れる場合だけ特化対象になる（[nested.rs:225-289](../reference/nano-lean/src/kernel/inductive/nested.rs#L225-L289)）。

- container parameter 各々の自由変数は、現在 family の parameter locals のみに制限する。ここに constructor-local や内側 binder local があれば `nested inductive parameters contain constructor-local variables`。
- `container levels nested_args` を `aeq` で比較して auxiliary を再利用する。同じ application を二重に作らない。
- 新規なら container の **全 mutual member** に `add_auxiliary` を行い、head と同じ member の aux を選ぶ。
- 置換結果は `Aux.{現在familyのparams} family_params tail_args` とし、container 自体の tail indices は保持する。

auxiliary 名は先頭 family に `_nested_N` を付け、N を増やしながら環境・reserved set の双方で type 名、rec 名、全 ctor 名を避ける。候補 type/rec を reserved へ入れてから ctor も個別に予約する（[nested.rs:291-316](../reference/nano-lean/src/kernel/inductive/nested.rs#L291-L316)）。

`add_auxiliary` は source の universe parameter 数を確認し、source type と各 source ctor type に宇宙置換→nested parameter の instantiate を行う。instantiate は構文的に Pi を取るため不足なら `missing nested inductive parameter`。aux type/ctor の外側には現在 family parameter telescope を付ける。aux metadata の indices・field 数・constructor index は source から引き継ぎ、`auxiliaries` には `(aux ctor, original ctor)` の対応と、後で復元するための元 application を保存する（[nested.rs:318-378](../reference/nano-lean/src/kernel/inductive/nested.rs#L318-L378)）。

#### 12.3 復元と binder-aware な DAG cache
`restore` は nested がなければ何もしない。あれば aux type/ctor を truncate で削除して、復元済み original type/ctor だけ残す。original ctor の型、全 recursor の型・RHS を `restore_expr` する（[nested.rs:475-519](../reference/nano-lean/src/kernel/inductive/nested.rs#L475-L519)）。

- aux recursor は先頭 family 名に `rec_(i+1)` を付けた名前へ変え、aux constructor は対応する元 constructor 名へ戻す。
- aux recursor の参照が無引数 Const なら即 rename。application 中なら一旦何も置き換えず、rewrite が head Const に到達したところで rename する。
- aux type/ctor application は少なくとも現在 family params 数の args を要求し、実際の宇宙 level と args を保存した元 application へ代入する。ctor なら元の container level と parameter args を取り、元 constructor 名を適用し直す。最後に family params 以降の tail を復元して付ける。
- `all` は原 family 名に戻す。aux type/ctor は消えるが、nested 用の追加 recursor は復元後の名前で残る。

`restore_expr` は特筆すべき二段階最適化を取る。まず Shared pointer memo を使う Closed walk を行うが、aux application が binder を含み、代入する parameter に loose bound variable があれば `loose=true` にしてその replacement を保留する。最後に loose が一つでもあれば、最初の結果を捨てて、binder を必ず開く非 memo の Open walk で全体をやり直す。pointer だけの memo を文脈依存の置換に使って capture/誤共有しないためである（[nested.rs:79-133](../reference/nano-lean/src/kernel/inductive/nested.rs#L79-L133)、[nested.rs:381-473](../reference/nano-lean/src/kernel/inductive/nested.rs#L381-L473)）。

### 13. 実際の inductive export との照合

`validate_inductive_export(actual,expected)` で、生成された正準形と入力 metadata を照合する（[inductive/validate.rs:5-54](../reference/nano-lean/src/kernel/inductive/validate.rs#L5-L54)）。

- type/ctor の個数、recursor 個数を確認。
- types は zip 順に name, params, all, constructors, num_params, num_indices, num_nested を完全比較。recursive も完全一致。expected の reflexive が Some のときは actual も同じ Some を要求する。
- constructor は expected ごとに actual を名前検索し、actual type の sort を取ってから expected type との conversion を要求する。
- recursor も名前検索して `validate_recursor`。

`validate_recursor` はまず all / params・indices・motives・minors の数 / k を確認する（[inductive/validate.rs:56-109](../reference/nano-lean/src/kernel/inductive/validate.rs#L56-L109)）。

- large elimination の fresh universe を持たない expected では、actual params が type params と完全一致することを要求し、Prop からの偽 large elimination を拒否する。
- fresh universe がある場合は `large_params(actual,type_params)`：長さ +1、tail が type params と一致、先頭 fresh 名が type params に含まれない。
- actual params から expected params の `Level::Param` への置換を作り、actual recursor type/rule を expected の宇宙名へ写す。
- 型が α等価なら受理し、そうでなければ actual type を sort して expected と conversion。
- rule 数、rule 順の constructor/num_fields を照合。RHS が α等価なら受理。違えば expected RHS の型を推論し、actual RHS をその型に check し、さらに actual も expected も conversion で一致するか調べる。

この順序により、ただ RHS 同士が defeq になるだけの ill-typed な forged RHS は通らない。

### 14. neutral recursor の structure/K 縮約と projection metadata

`reduce_neutral_recursor(head,args)` は evaluator の通常 iota が失敗した場合の追加規則である（[inductive/reduce.rs:5-88](../reference/nano-lean/src/kernel/inductive/reduce.rs#L5-L88)）。

1. head が登録 recursor でなければ None。
2. 最初の rule の constructor が属する type が structure かを見て、K でなく structure でもなければ None。rule がなければ structure=false。
3. args が major を含んでいなければ None。
4. K なら major をそのまま、非 K なら WHNF する。Nat/String は constructor 形状へ変換する。
5. major が登録 constructor でなく、structure なら `eta_expand_major` を試す。
6. K で constructor が rule に一致しなければ、最初の rule を使って `k_major` を試す。
7. 得た constructor の rule を探し、spine 長が `ctor.num_params+rule.num_fields` なら、通常 iota と同じ `prefix + fields + major の後の余剰 args` を置換済み RHS へ適用した Expr を返す。

`eta_expand_major` は structure のみ。major の型を WHNF し、当該 inductive、かつ sort が Prop ではないこと、type args が parameter ちょうどであることを確認する。constructor head に parameter 型の levels を使い、params に各 field projection を追加して、構文上 constructor が現れたものとして再試行する（[inductive/reduce.rs:90-113](../reference/nano-lean/src/kernel/inductive/reduce.rs#L90-L113)）。

`k_major` は単一 zero-field constructor の K 状況で、constructor を recursor の宇宙置換と recursor parameters で作る。major の型とこの replacement constructor の型が等しいかだけを比較し、等しければ major を constructor＋params とみなす。major 本体を評価しないことで、任意の proof が proof irrelevance で zero-field constructor と等しいことを使う（[inductive/reduce.rs:115-147](../reference/nano-lean/src/kernel/inductive/reduce.rs#L115-L147)）。

`projection_ctor` の検査は：指定 head が Const、その type 名が projection 名と一致、登録 inductive、constructor が一つ、head arity が `num_params+num_indices` と完全一致、index が field 数未満。最後に constructor type を level instantiate して `(num_params,type)` を返す。したがって projection は単一 constructor でも indices のつもりを読み落とさない（[inductive/reduce.rs:168-192](../reference/nano-lean/src/kernel/inductive/reduce.rs#L168-L192)）。

### 15. 組込み literal と primitive reduction

#### 15.1 primitive 名と型の検査
`primitive::validate` は、Nat 0/succ/二項算術、Bool、Char、String、List など 27 の予約名について、宇宙変数個数と型の **α等価** を要求する。plain name と JSON encoded name のどちらでも、先頭が `[` かどうかで符号化を選ぶ（[primitive.rs:17-98](../reference/nano-lean/src/kernel/primitive.rs#L17-L98)）。

例えば List は `List.{u} : Sort(succ u) -> Sort(succ u)`、`List.nil : ∀A:Sort(succ u),List A`、`List.cons : ∀A, A -> List A -> List A`。String.ofList は universe 0 の `List Char -> String`。prelude 自動登録ではなく、同名を勝手な型で宣言できないことを保証する機構である。

なお trust model 文書が明示するように、名前・型だけは正しく本体が偽の `Nat.add` は置換 reduction と食い違う可能性がある。`--prelude` で trusted export と primitive closure を照合するのは別層の防御で、kernel の `validate` だけでは本体を信頼済み primitive と比較しない（[docs/TRUST.md:3-14](../reference/nano-lean/docs/TRUST.md#L3-L14)）。

`builtin_name` は encoded 名の宣言が存在すれば encoded を優先し、なければ plain 名を使う。`literal_type(Nat/String)` は builtin 型定数そのものを推論し、その型が `Sort(1)` と conversion で等しいことを確認してから literal 型を返す（[primitive.rs:179-199](../reference/nano-lean/src/kernel/primitive.rs#L179-L199)）。

#### 15.2 Nat / String
`NatOp::parse` は plain `Nat.<op>` と JSON `["Nat","<op>"]` を認識する。演算規則（[primitive.rs:101-176](../reference/nano-lean/src/kernel/primitive.rs#L101-L176)）：

- sub は飽和減算、div 0=0、mod 0=a、gcd と bit and/or/xor は BigUint。
- pow は exponent が `u64` かつ `2^24` 以下、`a.bits()*exponent <= 2^26` の場合だけ実行。上限外は primitive reduction を諦め、定義の delta 側へ進める。
- shiftLeft は a=0 なら即 0、それ以外は shift が `2^24` 以下のときだけ。shiftRight は shift が u64 に入れば shift、入らなければ 0。
- beq/ble は Bool.true/false の Const、succ は Nat へ 1 を加える。

`reduce_primitive` は宇宙なし・完全一致 arity のみ受理し、各 input を `natural_value` で WHNF する。数値に直せない、上限で演算を decline した場合は None（[primitive.rs:239-277](../reference/nano-lean/src/kernel/primitive.rs#L239-L277)）。

`nat_constructor(0)` は Nat.zero、それ以外は `Nat.succ (literal n-1)`。`string_constructor` は Unicode scalar 値である Rust `chars()` を逆順にたどり、各 codepoint を `Char.ofNat` にして universe 0 の `List.cons` を作り、最後を `List.nil Char`、全体を `String.ofList` で包む。文字ごとに tick する（[primitive.rs:201-237](../reference/nano-lean/src/kernel/primitive.rs#L201-L237)）。

### 16. quotient の登録と elimination

通常宣言では `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind` の plain/encoded 名を予約する。`init_quotient` は type→ctor→lift→ind の順で `declare_quotient` する（[quotient.rs:129-167](../reference/nano-lean/src/kernel/quotient.rs#L129-L167)）。

`declare_quotient` は kind から正しい定義を選び、name と universe 数、既に `quotients` へ登録済みの prerequisites を確認する。each 場合、標準 Eq の検査に入り、次に与えられた型を sort して、定義された signature と conversion する。Quot type だけは `Sort u` に加えて lifted 版 `Sort(max 1 u)` も許す。成功後に axiom として `declare_unreserved` し、名前を `quotients` に登録する（[quotient.rs:158-198](../reference/nano-lean/src/kernel/quotient.rs#L158-L198)）。

Eq 要件は単なる同名 axiom では不十分で、inductive metadata が params 1、num_params 2、num_indices 1、constructors=[Eq.refl]、refl の owner/params が正しく、Eq と Eq.refl の型も期待形に conversion することを要求する（[quotient.rs:200-248](../reference/nano-lean/src/kernel/quotient.rs#L200-L248)）。

`Quot.lift` と `Quot.ind` の major/function index は、検査済みの名前にだけ対応付ける。登録 `quotients` 集合にない同名宣言には reduction を適用しない（[quotient.rs:251-268](../reference/nano-lean/src/kernel/quotient.rs#L251-L268)、[term/names.rs:1-13](../reference/nano-lean/src/term/names.rs#L1-L13)）。

### 17. export worker 用宣言 cache

通常 declaration 検査とは別に、export 並列 worker が条件付き環境を使う仕組みがある（[export_validation.rs:1-81](../reference/nano-lean/src/kernel/export_validation.rs#L1-L81)）。

- `validate_export_dependencies` は依存を順に仮定して target だけを通常検査する使い捨て環境を作る。ordinary dependency は未検査で仮定し、inductive/quotient dependency は登録規則が必要なので検査する。結果は coordinator が普通の依存を別途検査することが条件である。
- target は Theorem なら body 必須で `declare_theorem`、Definition/Opaque なら `declare` で Definition のみ transparent、Inductive/Quotient は dependency と同じ登録途を使う。
- ordinary declaration の `order` を export index に戻すことで、worker 間の条件付き環境でも conversion の delta 選択が本物の宣言順と一致する。

`ExportSession` は環境と検査済み index 集合を保持する。`begin(target)` は known が 8192 を**超えた**とき、または target が前 target 以下なら全 reset して target を設定する。`validate` は begin 済み target を取り、work counter を装着して `extend` し、失敗時は全 reset する（[export_validation.rs:90-143](../reference/nano-lean/src/kernel/export_validation.rs#L90-L143)）。

`extend` の各 dependency は index<target で、まだ known でないことを要求する。仮定後、ordinary なら export index を `order` に設定して known にする。target も検査後に同じ処理をする。opaque target は型検査されても `value=None` で残り、後続 target から unfold できない（[export_validation.rs:145-173](../reference/nano-lean/src/kernel/export_validation.rs#L145-L173)）。

### 18. エラー・予算・再現時の不変条件

`Error` は Rejected / Unsupported / Exhausted(Budget) / ProbeExhausted / Internal を区別する。`Error::context` は Rejected と Unsupported だけに文脈を付け、予算・probe・internal はそのままにする（[kernel.rs:23-46](../reference/nano-lean/src/kernel.rs#L23-L46)）。

再現で特に落としやすい不変条件をまとめる。

1. **検査してから登録する**：通常 body は typecheck 後に保存し、opaque は body を捨てる。inductive は失敗時に全名を rollback する。
2. **prop proof は型だけを比較する**：ただし公開 `def_eq` では両 input を先に型検査する。型比較中の `types=true` では proof irrelevance/ηを再帰適用しない。
3. **checking=false は skipped check 用の別 cache**：checking=true の型推論結果を流用できても逆は不可。Lam は domain/body の全検査を遅延する。
4. **cache key は context を含める**：構文 ID だけの infer/reduction/quote cache は禁じ、loose dependency・scope・quote depth・unfold mode を保持する。semantic cache は graph ID が closure context を一意化しているから session 内で安全。
5. **transparent delta flag と強制評価を混同しない**：unfold=false でも beta/iota 等は進み、projection/major/primitive が unfold=true で必要なものを強制する。
6. **WHNF 後も delta を選ぶ**：semantic conversion は early congruence、次に declaration order による delta、その後に literal・η・unit-like の順を守る。
7. **証明引数を skip する key は universe ごと**：Summary は 64 引数まで、再帰計算中は保守的 default、16 instance で clear。
8. **binder の α等価と cache を一致させる**：構文 key は binder pattern を無視するが、free Name の同一性は保持する。`open_at` と nested restore は文脈によって結果が違うので、適切な scope と二段階 walk が必要。
9. **recursor reduction の引数順を守る**：RHS へは `params,motives,minors + fields + major 後の余剰引数`。recursive IH は全 recursive field のみ出現順で、対応 target recursor・ indices・関数適用を含む。
10. **projection の Prop 制限は依存性込み**：field 0 だけを見る、source type が Prop なら全 projection を拒否する、のいずれでも実装と一致しない。
11. **positivity と singleton elimination は WHNF 後に決める**：ただし recursive/reflexive metadata など一部は元 field の構文的 `occurs` / Pi 判定を使う。
12. **容量制限は意味を変えない eviction**：nodes/applications の二世代化、Weak frame/value、quoted/proof_status/relevance clear は性能とメモリの工夫。probe fuel は論理結果を断定せず delta へ fallback させるため、途中失敗を最終不等号と区別する。

resource の stack floor は OS thread stack 属性と SP 比較で決め、Linux では `base+size` を top、`top-size + min(1MiB,size/2)` を floor とする。呼び出し thread 固有の floor なので `Checker` を別 thread で作る必要がある深い検査には `resource::on_stack` を使う。これは conversion 論理ではなく再帰実装を守る層である（[resource.rs:1-62](../reference/nano-lean/src/resource.rs#L1-L62)）。

### 19. 調査範囲外・未検証事項

- 本稿の挙動は上記ソースの静的読解に基づくものであり、今回はソース変更もテスト実行もしていない。
- `unbound` 自体の内部アルゴリズムはこの repository の対象外なので、ここでは nano-lean が呼び出す API と、それを前提とする不変条件を列挙した。実装を別言語へ移植する場合は、capture avoiding な `bind/unbind/instantiate/subst/aeq/fv` を同等に用意する必要がある。
- `--cache` ファイルによる「accepted declaration を skip する」永続 cache、fast/value checker 用の arena memoization は main kernel の `Checker` / evaluator cache とは別物なので、本節には混ぜていない。trust 済み入力として扱うファイル cache も含めた場合は `src/cache/**` と CLI 層の調査が別途必要である。

## nano-lean：帰納型・nested/相互再帰・再帰子・quotient の実装調査

### 1. 全体構造と検証経路

対象コードには、帰納型を扱う系が大きく分けて二つある。

1. **import 済み項を直接検査する主経路**（以下 native 経路）
   - `src/checker/native_inductive.rs` が型・コンストラクタ・strict positivity・nested 展開を担う。
   - `src/checker/native_inductive/recursor.rs` が期待する再帰子を構成し、export 上の再帰子と照合する。
   - obligation をまとめて `src/value_checker/decl.rs` の value core に投げ、必要な所だけ term core が再判定する二層構造。
2. **独立した reference kernel による生成・照合経路**（以下 reference 経路）
   - `src/kernel/inductive.rs` および `src/kernel/inductive/{generate,nested,elim,validate}.rs`。
   - nested を実際の補助帰納型ブロックへ展開し、通常の帰納型と同じ生成器で再帰子を作り、最後に元の nested 表現へ復元する。
   - export validation や native が処理しないブロック、native nested 判定からのフォールバックに使われる。

呼び出し側は `Tc::check_inductive`（`reference/nano-lean/src/checker/inductive.rs:62-96`）。ブロック開始 declaration 以外は即座に成功し、ブロック全体の検査は一度だけ行う。普通は `check_block` を使うが、型区間が `Ind` で構成されないブロックは最初から `check_existing` の reference 経路へ送る。

nested ブロックについて native が **通常の rejection** で失敗した場合だけ、failure を消して reference 経路で決定し直す。`invalid inductive flags...` で始まる rejection、resource 等の decline、成功時にはフォールバックしない。fallback が成功しても store に format 3.2.0 の flags があれば `nested block accepted only without its flags` として decline する。これは reference kernel が flags を入力として尊重しないためである（同ファイル 77-95 行）。また arena 枯渇による通常の reference fallback 自体も、`store.flagged` では無効化される（`src/checker/mod.rs:104-125`）。

import は 1 ブロックを「全 type、全 ctor、全 rec」の連続区間にし、`Block { start, types_end, ctors_end, end }` を全構成員の名前に対応づける（`src/import/json.rs:300-330`）。`isUnsafe` は type/ctor/rec の各員で拒否される。format 3.2.0 では 5 flags が `isImpredicative=1`、`isK=2`、`hasProjections=4`、`hasEta=8`、`hasLargeElim=16` に decode される（`src/import/json.rs:410-426`、`src/term/decl.rs:20-50`）。

---

### 2. native 経路の検査順序と不変条件

`Tc::check_block`（`src/checker/native_inductive.rs:405-435`）の順序は次の通り。順序は、参照可能範囲 `limit` とセットで重要である。

1. 典型的な 1 ブロック分として expression DAG・memo を 4096 件ずつ reserve。
2. `block_members` で区間の variant、空でない type 列、全員の `decl_idx == 自分の index` を確認（497-519 行）。これで重複名・別 declaration へのエイリアス・区間崩れを防ぐ。
3. 先頭 type の universe パラメータが重複しないことを確認。`limit = block.start` で `check_types`。
4. `limit = types_end` として、結果 universe が Prop 相当かを判定し、block flags を検査。その後 `check_ctors`。
5. member flags を検査し、nested family の index telescope を本体の index telescope 列へ追加。
6. elimination 方法を決め、`limit = ctors_end` で motive/minor premise を生成。
7. 期待再帰子型・計算規則を作り、全再帰子を照合。規則内部の相互再帰呼び出しを許すため、規則検査中だけ `limit = block.end` に進める。

`telescope`（190-211 行）は連続する構文上の `Pi` の body を毎回 instantiate せず、非 Pi を `whnf` する必要が生じた所でまとめて置換する。binder domain だけはその時点の先頭 locals で置換する。`open_params` は最初の型から共通 parameter locals を作り、後続の mutual type/ctor では `consume_params` が各 domain をその共通 local の型と `def_eq` 比較する（241-288 行）。

Lean が binder を開くとき落とす gadget も再現している。`binder_ty`（213-239 行）は先頭から、`outParam`/`semiOutParam` の 1 引数 application は全体を、`optParam`/`autoParam` の 2 引数 application は型引数を取り出し、これを繰り返す。生成再帰子が gadget を含まないため、これをしないと binder 単位の一致が崩れる。

#### 2.1 value core と term core の役割分担

obligation は `RecCheck` に分類される（`src/value_checker/decl.rs:132-140`）。

- `Sort(ty)`：型が well-formed で sort を持つ。
- `Ctor(ty, np, bound)`：parameter 以降の binder の universe が `bound` 以下であることも一括検査。
- `Type(actual, expected)`：再帰子型の照合。
- `Rule(actual_rhs, expected_rhs)`：計算規則の照合。

再帰子型・規則が期待項と interned identity で一致すれば、生成元が既に検査済みの仕様であるという理由で再型検査を省略する。異なる場合だけ、value core が型検査・評価・`def_eq` を行う（167-202 行）。`RecChecker` は同じ value core を次の obligation batch に使い回して評価結果を共有するが、limit が後退する場合や batch が失敗した場合は破棄する。各 batch では substitution、universe parameters、limit、steps を設定し直す（215-254 行）。

value core が拒否した場合、native はそれだけで輸入を拒否せず、term core で理由を確定させる。再帰子では最初に拒否された obligation から順に検査し直す。型なら `incorrect recursor type`、規則なら一旦両者の型を比較してから両 rhs を比較し、どちらも `incorrect recursor computation rule` とする。term core も全て通ったのに value core が拒否した場合は `the cores disagree on an inductive` の **internal error** であり、黙って片方を信じない（`src/checker/native_inductive/recursor.rs:222-277`）。

---

### 3. 型・コンストラクタ・相互再帰の検証

#### 3.1 型と mutual block

`check_types`（`src/checker/native_inductive.rs:521-581`）は全 type に以下を課す。

- universe parameter 列、parameter 数、`num_nested`、順序付き `all` が先頭 type と完全一致。
- 各型全体が well-formed。
- parameter telescope 後に残る binder 数が `num_indices` と一致。
- 残りが `Sort level` で終わる。
- mutual の全員の結果 level が universe equivalence で一致。

最初の parameter prefix だけ fresh locals を作り、後続は型の defeq まで含めて同じ prefix を消費する。従って「名前と個数だけ同じ」では不十分で、依存 parameter の型も一致しなければならない。

#### 3.2 コンストラクタ shape

`check_ctors`（583-699 行）は、export の ctor 配列順ではなく、**type の並び → 各 type の `ctors` に書かれた順**で処理する。各 ctor について、

- 指定名の declaration が存在する。
- `induct` が owner、`cidx` が owner 内 index、universe parameters と `num_params` が block と一致。
- ctor 型全体が well-formed。
- 本体 parameter prefix が共通 parameters と defeq で一致。
- 残りの telescope が field 列と戻り値に分かれ、field 数が `num_fields` と一致。
- 戻り値が owner 自身の family application。
- 元 type から到達した ctor 総数と、ブロック内の実 ctor declaration 数が一致（余分な ctor を拒否）。

戻り値を含む family application の判定は `Family::application`（79-101 行）に集約されている。通常 family では、

- head が block の type 名。
- universe levels が block の parameter 列と一致。
- 最初の `num_params` 引数が共通 parameter locals と完全一致。
- 総引数数が `num_params + num_indices` と一致。
- index 引数に block family の再帰出現を含まない。

この判定を戻り値、recursive field、strict positivity で共有するため、過剰・不足 application、非一様 parameter、違う universe instance、再帰 index が別々に抜けない設計である。

#### 3.3 field universe と recursion metadata

`shape`（701-732 行）は field ごとに universe 制約と positivity を検査する。reference generator も同じく、結果が Prop でなければ field type の所属 universe `l` が結果 universe `u` を超えないことを `max(l,u) ≡ u` で確認する（`src/kernel/inductive/generate.rs:116-174`）。

native の新 flags では、Prop で `IMPREDICATIVE` が立つ場合だけ、この上限を課さない。flags がない旧形式では Lean 4.35 系に合わせて Prop を無制限に扱う。Prop なのに `IMPREDICATIVE` がない新形式では、field universe を 0 以下に制限する。

ここにも batch 最適化がある。各 ctor について、結果が non-Prop かつ構文上の `Pi` 数が `num_params + num_fields` 以上なら `RecCheck::Ctor` で field 上限まで value core に検査させ、成功時は term core の field ごとの検査を省く。構文上の保証がなければ `RecCheck::Sort` だけにし、telescope/whnf 後の実 field に対して native が上限を確認する（`src/checker/native_inductive.rs:588-615`、`src/value_checker/decl.rs:142-165`）。nested 補助 ctor はこの value batch を通さず、常に必要な field 検査を行う。

全 field（nested 補助 family の field を含む）を見た後、family の出現が一つでもあれば全元 type の `is_rec` を真に要求する。また family が出現し、field type が構文上 `Pi` なら共通の `reflexive` も真になる。全元 type に同じ計算値を要求し、`is_reflexive` が省略された旧形式では後者の比較を省略する（645-660 行）。

---

### 4. strict positivity の正確な手順

実装は `check_positivity`（native: `src/checker/native_inductive.rs:361-385`）と `Family::positive`（reference: `src/kernel/inductive/generate.rs:41-63`）が対応する。

1. field type を `whnf` する。
2. family が出現しなければ無条件に受理。
3. 出現があり、WHNF が `Pi d → b` なら、domain `d` に family が**少しでも**出現すれば `negative inductive occurrence`。そうでなければ fresh local で body を開き、再帰する。
4. Pi 以外で family が出現するなら、項全体が前節の正当な family application のときだけ受理。それ以外は `invalid recursive inductive occurrence`。

すなわち普通の strictly positive な高階再帰 field `f : Π x̄, I p i` を許し、`(I → X) → I` 型の負の出現を domain の検査で拒否する。出現探索は `Const`、`Local`（native の nested 補助 local）、`App`、`Pi`/`Lam` の domain/body、`Let` の type/value/body、`Proj` を辿り、DAG の二度見を防ぐ set を持つ。aux 展開後は、nested 出現も補助 local として同じ検査を通る。

field type が unfold して自分自身への Pi を返すと、whnf cache hit だけで再帰が進み、`tick` だけでは尽きない場合がある。このため positivity の再帰入口には別の stack guard がある（native 361-364 行、reference 41-45 行）。

nested parameter に constructor-local を置くケースは、positivity より先に専用エラーとなる。例えば nested 引数の内部に family を関数矢印の domain として含める場合は、展開後の strict positivity で `negative inductive occurrence` になる。両方の case が `tests/export.rs:433-503` の mutation test にある。

---

### 5. native の nested/相互 nested 展開

#### 5.1 発見と置換

native は実補助 declaration を環境へ追加せず、コンストラクタ型を「検査用の拡張 family」へその場で展開する。`Family` は元 type 名に加え、nested ごとの `aux` local、`apps`（復元先の `J Ds`）、index 数を保持する（`src/checker/native_inductive.rs:43-101`）。

`expand`（745-787 行）は Lean の `replace_all_nested` と同じく、**外側の application を先に試し、置換した項の内部には降りない**。出現がない部分式はそのまま返し、`App`、`Pi`、`Lam`、`Let`、`Proj` を再帰的に再構築する。

`nested_occurrence`（789-825 行）が nested と認める条件は、

- spine head が現在の block 自身ではない、既に宣言された inductive `J`。
- 少なくとも `J.num_params` 個の引数 `Ds` がある。
- `Ds` の少なくとも一つに現在 family が出現する。
- 全 `Ds` が closed で、constructor-local を含まない。

置換は `J Ds` の specialized application を key にして既存の nested を探し、なければ `add_nested`。該当 aux local に、parameter 以降の index 等の残り引数を付けた項へ置き換える。`Ds` を含む key には head の universe levels も残るため、同一 container の別 universe/別 parameter specialization は別 family になる。同じ specialized application の再利用は interned 項の `same` で行う。

#### 5.2 補助 family の追加

`add_nested`（827-886 行）は `J` だけでなく、`J.all` の **mutual family 全員を family 宣言順に**追加する。これにより `node : Lefts MutualContainer → MutualContainer` のような、nested 先が相互帰納型の場合も `Lefts` と `Rights` の motive/minor/recursor が揃う。

各 source member に対して、

1. occurrence の universe 引数数を検査。
2. source family 内で parameter 数・universe parameter 列が同じことを検査。
3. source type を levels と `Ds` で instantiate。
4. index telescope を開き、個数と終端 sort を検査。
5. 結果宇宙が外側 block の結果宇宙と同じことを検査。
6. source type `J Ds` と、それを表す aux local、index 数、source metadata を登録。

この追加中に `J` 自身の aux index を覚え、呼び出し元の occurrence はそこへ接続する。外側 ctor だけでなく、追加した nested family の各 ctor も同じ `expand` に通すので、`List (List T)` や後続の別 nested も検出できる。処理ループの上限が `types.len() + cs.nested.len()` と動的に伸びる点が重要である（583-643 行）。

nested 補助 ctor は source declaration の型を universe instantiate して parameter `Ds` を消費し、source ctor 名で lookup する。source inductive 自体が以前に拒否されていて ctor metadata が食い違う可能性まで考慮し、ctor の universe 数を instantiate 前に別途確認する。補助型の実数が `types[0].num_nested` と一致しない場合は `incorrect nested inductive count`。

#### 5.3 再帰子生成時の復元

aux local は検査用の仮想宣言であり、exported recursor には出せない。native は `restore` が aux locals を abstract して `fam.apps = J Ds` で置き戻す。binder type と body の両方に適用しながら `bind`/`bind_after` が Pi/λ を組み立てる（306-359 行）。aux がなければ即座に元項を返す。

nested の major head には aux local ではなく最初から `fam.apps` を使う。これにより nested family の motive/minor/rule も、export 上の `List ...` 等の source application を参照する形になる。

---

### 6. reference の nested 展開・復元アルゴリズム

reference は nested を「一旦、普通の大きな相互帰納 block に完全展開し、生成後に元表現へ縮約する」方式である（`src/kernel/inductive/nested.rs`）。

#### 6.1 展開前処理

`NestedExpansion::new`（144-223 行）は、

- 先頭 type から enclosing parameters を開く。
- 入力 recursors を捨て、生成器で作り直す。
- ctor を type ごとの宣言順に並べ替え、missing/extraneous を検査。
- 元 type/ctor/rec の全ての名前を reserved とする。
- 全展開を通じて 100,000 回の訪問 fuel を共有。

ctor を一つずつ処理し、追加された補助 ctor にも同じループを回す。再帰名がない部分式については `occurs` で family がないと分かった時点でその shared 項をそのまま返す。binder のある型は `unbind_ref` で開いてから再帰するので、constructor-local が誤って enclosing parameter として扱われない。

#### 6.2 補助名と全相互 family

nested occurrence の判定は native と同じ方針だが、closed 条件は「各 nested parameter の自由変数が、enclosing parameter 名の集合に含まれる」として実装される（225-289 行）。dedup key `J levels Ds` は alpha-equivalence (`aeq`) で比較する。

補助型名は `最初のtype._nested_N`、補助 ctor は `aux.ctor_i`、内部 rec は `aux.rec`、公開する nested rec は `最初のtype.rec_{i+1}`。`fresh_auxiliary_name`（291-316 行）は、環境・reserved の双方について、aux 名、aux.rec、source 全 ctor 名の衝突を避けて N を増やす。公開 rec 名を含む元ブロックの名前も最初から reserved なので、既存の `Rose._nested_1` 等を上書きしない。

`add_auxiliary`（318-379 行）は native と同様に source の mutual family 全員を追加するが、こちらは実際に `InductiveType { name: aux, ... }` と全 auxiliary constructors を block に足す。補助 type/ctor の型には enclosing parameter telescope を前置し、source の levels・nested parameters を代入する。metadata も enclosing parameter 数、source index 数、block の universe parameter 列に合わせる。

#### 6.3 特殊化で消える前の型検査

nested の場合だけ、`expected_inductive` は specialisation 前の元 type/ctor を一度検査する。まず元 type を一時登録して自己・相互参照を可能にし、各型を `sort`、各 ctor 型も `sort` してから一時登録を外す（`src/kernel/inductive.rs:399-443`）。nested container の parameter が specialized auxiliary の結果から消えても、元の引数式に潜む ill-typed 部分を見逃さないためである。`tests/export.rs:370-378` がこの回帰を固定している。

その後、拡張 block の通常 generator を動かし、`NestedExpansion::restore` で元の type/ctor だけを残し、全ての再帰子を復元する。補助型・補助 ctor の一時宣言は環境から外し、公開 API には `_nested_` が残らない。

#### 6.4 復元と binder-safe メモ化

`restore`（475-510 行）は、

- generated types/ctors を元の個数へ truncate（aux rec は残す）。
- type/rec の `all` を元 family 名へ戻す。
- 元 ctor 型、全 rec 型と全 rule rhs から aux 型・aux ctor を source application/source ctor へ戻す。
- aux rec 宣言名を `最初のtype.rec_i` へ改名。
- rule の ctor 名を source ctor 名へ戻す。

`restore_walk`（395-473 行）は、aux type/ctor で enclosing parameter より短い application を `unsaturated nested auxiliary application` として拒否する。aux rec は裸の head に現れた時に公開名へ変え、application 全体では子の head を再帰処理する。source ctor の復元では、nested application の head から実際の universe levels を引き継ぎ、parameter 以降の tail を復元して付け直す。

性能と binder 正しさのため、復元は二段階である。

- 最初 `Walk::Closed`：`Shared<Expr>` の pointer address を key にした memo で DAG を一度だけ復元。
- auxiliary application に binder を含み、かつ代入する enclosing parameter 実引数に loose bound variable があれば、この memo は binder 非依存という前提を満たさない。loose flag を立て、その項を保存して、式全体を `Walk::Open` でやり直す。

後段は binder を開く非 memo 版で、捕捉や別 binder 文脈の誤共有を防ぐ。この分岐があるため、単純な全要素 pointer memo に置き換えてはいけない（`rewrite_closed`、`Walk`、`restore_expr`: 79-134、381-393 行）。

---

### 7. elimination、K、flags の決定

共通 helper は `src/kernel/inductive/elim.rs:14-42`。ここでいう `positive` は strict positivity ではなく、**結果宇宙の全 universe parameter を 0 に代入しても Prop と等しくない**、すなわち「確実に positive universe」という意味である。

旧形式/reference の large elimination 判定は、

1. definitely positive → large。
2. そうでなく、mutual type 数 > 1、または全 ctor 数 > 1 → small。
3. 単一 type で ctor 0 → large。
4. 単一 type・単一 ctor → その唯一 shape の全 field について、「field type が Prop」または「その field local 自体が ctor 戻り値 index に現れる」なら large、それ以外 small。

K-like は「結果 Prop、family 数 1、全 block の shape 数 1、その唯一 shape の field 数 0」のときだけ真である（30-35 行）。

large なら再帰子 universe parameters は元の列の前に fresh elimination universe を一つ足し、motive は `Sort fresh`。reference の生成名は `_rec.u` で、衝突する限り `_` を追加する。small なら元の universe parameter 列だけで motive は `Prop`（`src/kernel/inductive/generate.rs:176-222`）。`large_params` は実際の再帰子列について「長さが +1、後ろが元列と同じ、先頭が元列にない」を検査する。

#### 7.1 format 3.2.0 flags の追加条件

native は flags があるとき、単に flag を信用せず以下を確認する（`src/checker/native_inductive.rs:437-495`、`native_inductive/recursor.rs:12-82`）。

- `IMPREDICATIVE` と `LARGE_ELIM` の有無は mutual member 間で一致。flags 自体の有無も一致。
- `IMPREDICATIVE` は結果 Prop のときだけ。
- `K` なら、単一の元 type、その最初の member、Prop、単一 ctor・0 field。
- `PROJECTIONS` なら、その member が単一 ctor、index 0、非 impredicative。
- `ETA` なら、同 member に `PROJECTIONS` があり、かつ非再帰。
- nested family については、外側が Prop なのに fieldless 単一 ctor なら `nested isK`。外側が impredicative で source nested type が projectable なら `nested hasProjections`。
- `LARGE_ELIM` なら、非 impredicative で、かつ「definitely positive」「単一元 type で空」「単一元 type・単一 ctor で K または ETA」のいずれか。

flag による small elimination では exported computation rule は 0 本を期待する。旧形式には derived small elimination でも rule を保持する。K metadata 自体は flag ありなら `K` を、旧形式なら上述の K-like を使う。

---

### 8. 再帰子型と計算規則の生成

native の `premises`/`check_recursors` と reference の `recursors`/`minor_premise` は同じ形を作る（`src/checker/native_inductive/recursor.rs:84-220`、`src/kernel/inductive/generate.rs:224-342`）。

family を `Iᵢ`、共通 parameters を `p̄`、member i の index telescope を `x̄ᵢ`、motive の結果 level を `v` とする。

#### 8.1 motive

各 member（nested aux を含む）に一つずつ、

\[
  M_i : \Pi \bar{x}_i\,(a : I_i\,\bar p\,\bar x_i),\; \mathrm{Sort}\;v
\]

を作る。全再帰子が全 motive を共有する。i 番目の再帰子のフル型の結論は `M_i x̄ᵢ a`。

#### 8.2 コンストラクタごとの minor premise

ctor `c_j : Π p̄ f̄_j, I_owner p̄ j̄` に対し、minor `m_j` は次の形。

\[
  \Pi \bar f_j\;\bar h_j,\;
  M_{owner}\;\bar j\;(c_j\,\bar p\,\bar f_j)
\]

recursive field `f : Π ȳ, I_k p̄ z̄` ごとに、再帰仮定 `h` を次の形で一つ追加する。

\[
  \Pi \bar y,\; M_k\;\bar z\;(f\,\bar y)
\]

**全 field を先に並べ、その後に recursive field の出現順で全 IH を並べる。** 高階 field でも、直接再帰でも、mutual の別 member への再帰でも同じ `recursive_field` が判定する。nested aux owner は specialized family の motive を指す。

#### 8.3 prefix、各再帰子型、規則 rhs

共通 prefix は厳密に、

```text
全 block parameters → 全 motives → 全 minor premises
```

である。各 `I_i.rec` は、この prefix の後ろに **自分の indices と自分の major だけ**を取り、`M_i indices major` を返す。したがって、

```text
major_idx = num_params + num_motives + num_minors + num_indices
num_motives = 元 member + 全 nested aux member 数
num_minors  = 元 ctor + 全 auxiliary ctor 数
```

となる。再帰子名は通常 member が `I_i.rec`、nested の第 k 補助 member（1 始まり）が `最初のtype.rec_k`。

ctor c の計算規則 rhs は、概念的には、

```text
λ prefix fields,
  minor_c fields
    (λ ȳ, I_k.rec prefix z̄ (f ȳ))   -- 各 recursive field
```

であり、rule は owner の constructor だけを owner の rec に保持する。ただし `num_minors` は全 block 共通数である点に注意。native では nested local を restore しながらこの項を直接作り、export actual と defeq 照合する。reference では同じものをまず生成再帰子とし、actual とは後段の validator が照合する。

#### 8.4 metadata・照合・受け入れ

再帰子ごとに `all`（元 type 名だけ）、universe parameters、parameter/index/motive/minor 数、K、rule 数、各 rule の ctor・field 数・順序を確認する。新 flags による small elimination では rule 0 本、それ以外は owner の ctor 数。

reference の `validate_recursor`（`src/kernel/inductive/validate.rs:56-111`）は、actual universe parameter 名が generator の fresh 名と違ってもよいように、actual → expected の level substitution をしてから型と rhs を比較する。まず alpha-equality、違えば actual の型自体を検査して `conv` で比較する。rhs は期待 rhs の型を推論し、actual rhs をその型で check してから、両 rhs 自体も `conv` で比較する。

ctor は通常 block では新規生成せず、入力を clone して環境へ登録する。新たに作るのは再帰子と、nested の一時補助型・補助 ctor である。

生成・照合のため型 declarations を途中で環境へ追加するが、`Environment::declare_inductive` は失敗時に `declarations`、`inductives`、`constructors`、`recursors` から今回追加した名前を全て rollback する（`src/kernel/inductive.rs:319-331`）。nested 失敗時に private aux が漏れないことも source test 内で確認されている。

reference の closure 最適化として、共通 prefix 用の `Telescope` は local index → telescope position の map、および `(Shared pointer, k, binder depth)` を key とする abstraction memo を持つ。全 binder domain を一度だけ close して共有し、全再帰子型・全 rule で再利用する（`src/kernel/inductive.rs:135-222`）。

---

### 9. 通常再帰子・K・structure eta reduction の全分岐

主な位置は、term core `src/checker/whnf.rs:241-425`、value core `src/value_checker/whnf.rs:245-425`、reference evaluator `src/kernel/eval/reduce.rs:224-318` と補助関数 `src/kernel/inductive/reduce.rs:5-148`。

#### 9.1 共通の普通の iota reduction

recursor application が major argument を持たない（`args.len() <= major_idx`）なら stuck。major を WHNF して constructor が得られ、対応 rule がなければ stuck。constructor 引数列や universe 引数列の形が不正なら stuck とし、ここで改めて不正項を作らない。

得られた reduct は常に、

```text
level-instantiated rule.rhs
  （parameters, 全 motives, 全 minors の prefix）
  （constructor parameters を除いた全 fields）
  （major の後ろの余剰引数）
```

である。再帰結果関数への over-application も、最後の余剰引数で保存される。

major が `Nat` literal なら 0 は `Nat.zero`、正 n は `Nat.succ (n-1 literal)` に変換する。`String` literal は Unicode scalar ごとに `Char.ofNat` と `List.cons` を逆向きに積み、`String.ofList` application へ変換して WHNF する。これにより literal 上の `Nat.rec`/string recursor も同じ計算規則を通る。

旧形式では K-like が単一 fieldless Prop rec、structure が非再帰・単一 ctor・index 0。format 3.2.0 ではそれぞれ rec metadata の K、type の `ETA` flag で判定する。projection は別に `PROJECTIONS` flag で gate される（`src/checker/env.rs:35-67`）。

#### 9.2 K：major の証明本体を評価せず constructor へ差し替える

K の fieldless singleton では major が neutral proof でも、major の型が唯一 ctor の戻り値型と defeq なら、その ctor（parameter だけを適用）へ置き換えて rule を発火できる。

- term/value の `expose_ctor_when_k` は、major の**値ではなく型**を推論して WHNF し、期待する inductive と parameter を取得。唯一 rule の ctor をその parameters に適用し、推論した ctor 戻り値型と major 型が defeq なら差し替える。
- reference の `k_major` も同じ比較をし、recursor の level substitution から ctor universe を復元する。比較失敗・型 head 不一致・parameter 不足なら stuck。

reference evaluator は K について、major を eval する**前に** `reduce_neutral_recursor` を試す。テスト fixture の巨大 proof computation を評価しないための順序である（`src/kernel/eval/reduce.rs:228-247`、`tests/export.rs:62-66`、`tests/fixtures/TheoremReduction.lean`）。

#### 9.3 structure eta からの recursor 発火

非再帰単一 ctor なら、major が既に constructor の場合はそのまま rule を探す。そうでなければ、適切な major type を持つ neutral を `ctor params (Proj I 0 major) ...` へ展開し、通常の iota を適用する。

term core はまず `eta_major` で、literal・既存 ctor を除き、`structure_like` かつ rec level 数が inductive level 数 + 1 の場合に eta 状の constructor を組み立てる。それがだめなら major を WHNF し、literal 変換後でもなお constructor でなければ `expose_ctor_when_structure` が major 型・対象 inductive・非 Prop を検査して、level と parameters を揃えて展開する（331-425 行）。value core も同じだが、hot rule 派生中に open major があるときは K/structure を捏造しない（`src/value_checker/whnf.rs:335-352,367-425`）。

reference の `eta_expand_major` は、constructor の inductive が structure、major type の head/parameters が一致、type が非 Prop、parameter 数が一致した場合だけ展開する（`src/kernel/inductive/reduce.rs:90-113`）。K と違って ordinary major は先に WHNF/eval する。

#### 9.4 reference evaluator の二本立てと若干異なる arity 条件

reference evaluator は、empty rules では major を余計に force しない。K の事前 neutral 試行、major eval、literal 変換の後、head ctor と rule が完全に一致し、引数数が `ctor.num_params + rule.num_fields` と等しければ直接 rhs へ進む。そうでなければ全 args を quote して `reduce_neutral_recursor` に渡し、K と structure eta を含む最終分岐を試す。どちらもだめなら stuck neutral を返す（`src/kernel/eval/reduce.rs:248-316`）。

`reduce_neutral_recursor` 自体は、head が登録 rec でない、major 不足、K でなく structure でもない、rule/ctor 不一致、ctor field 数不正なら `None`。直接パスと同じく ctor application は params+fields の正確な個数を要求する。term/value core の low-level rule は、major fields が `nfields` 未満でないことと rec level 数を確認し、fields の末尾 `nfields` を取る。well-typed 入力では一致するが、低レベル分岐を再現する際はこの差を丸めない方がよい。

#### 9.5 reduction cache

- **term core**：eta/K/WHNF で正規化した major を含む全 args を canonical 配列にし、`(recursor名, universe levels, canonical args)` を key に、**作った reduct をそのまま** cache する。cache lookup は rule 探索前だが、canonical major 作成後である（`src/checker/whnf.rs:303-328`）。key 型は `src/checker/mod.rs:153-180`、per-declaration reset は 295-321 行。
- **value core**：`(recursor名, rule index, universe levels)` を key に、level instantiation/eval 済み rhs closure を cache し、prefix・fields・余剰引数は毎回 append する（`src/value_checker/whnf.rs:314-330`、key 宣言は `value_checker/tables.rs:104-113`）。
- **reference evaluator**：level substituted rhs を `(head_id, rule_index)` で cache。application 全体は `(head_id, 各 thunk の canonical key 列, unfold flag)` で cache し、524,288 件で新旧 2 generation を回す。visited 記録は 256 件まで（`src/kernel/eval/reduce.rs:7-13,46-56`、`src/kernel/eval.rs:50-75`）。

#### 9.6 under-applied constructor/recursor の eta

native の term/value conversion は、eta structure の constructor が `params+fields` 未満、または K/structure eta 可能な recursor が `major_idx` 以下の引数しか持たない場合も、両辺を arrow type で検査して fresh local に適用する eta を試す。term core は再帰する pair を `eta_open` に積み、同じ application spine を無限に eta 展開しない（`src/checker/defeq.rs:548-595`、`src/value_checker/conv.rs:676-721`）。reference conversion には明示の `partial` はなく、lambda との一般的な function eta がある（`src/kernel/conv.rs:174-194`）。

---

### 10. projection と structure 関連の付随規則

constructor/recursor reduction と同じ structure metadata を使う規則も揃っている。

- term/value の projection reduction は source を WHNF し、string literal なら constructor 形へ展開してから、head constructor の引数 `num_params + index` を取る（`src/checker/whnf.rs:222-239`、`src/value_checker/whnf.rs:228-243`）。
- reference evaluator は projection の inductive 名、field index の範囲、constructor の総引数数まで厳密に確認する（`src/kernel/eval/reduce.rs:116-150`）。
- projection の型推論は単一 ctor、parameter+index 数、field 範囲を検査し、依存 field のために前の field を `Proj` で ctor telescope へ代入する。Prop からの projection では、目的 field が data なら拒否し、さらに途中の依存 field が data に依存する場合も拒否する（`src/kernel/inductive/reduce.rs:168-235`）。
- structure eta conversion は、片方が完全適用された唯一 ctor なら、両辺の型が defeq であることを確認してから、全ての `Proj other i` と対応 field を defeq 比較する（同ファイル 237-260、native は `checker/defeq.rs:507-525`）。

native の新 flags では、この structure eta に `ETA`、projection 可否には `PROJECTIONS` が必要である。

hot definition 最適化も recursor blocker を理解する。32 回の unfold で、新鮮 locals 上で定義を評価し、recursor が待つ local major を constructor 分岐の木へ展開して derived rule を作る。arity ≤ 16、split ≤ 3、constructor ≤ 8、node ≤ 64、派生回数 ≤ 256、派生 budget は 65,536 steps 等で制限する。発火時は ctor 名・universe levels・総引数数を照合し、Nat/String literal も constructor へ読み替える。失敗時は通常 unfolding へ戻り、導出結果の発火だけを通常 cache に入れない（`src/value_checker/derive.rs:1-250`、`value_checker/whnf.rs:131-225`）。

---

### 11. quotient primitives の検証

対象は `Quot`、`Quot.mk`、`Quot.lift`、`Quot.ind` の 4 種だけ。native の本体は `src/checker/quot.rs`、reference は `src/kernel/quotient.rs`。

#### 11.1 前提と予約名

- `init_quotient` は Type → Ctor → Lift → Ind の順に登録する。
- `Quot` は前提なし、`Quot.mk` は検証済み `Quot`、lift/ind は検証済み `Quot` と `Quot.mk` を必要とする。
- 全ての種で標準 `Eq` を使えることを検査してから型照合する。
- import 時に kind と名前の一致（type→Quot、ctor→Quot.mk 等）を確認し、kind 不明を拒否する（`src/import/json.rs:182-196`）。store 完成時にも、4 名が `Declar::Quot` 以外に使われていれば `reserved quotient name ...`（`src/import/importer.rs:946-953`）。
- reference の通常 declaration と生成帰納 declaration の両方が予約名を拒否する（`src/kernel.rs:80-91`、`src/kernel/inductive.rs:350-366`）。

したがって、同じ名前の axiom を置いただけでは quotient の事前条件や後述の reduction は有効にならない。

#### 11.2 Eq の形

reference は、Eq が実際の inductive で universe parameter 1 個、parameter 2・index 1、constructor 列が `Eq.refl` だけ、refl も universe parameter 1 個で owner が Eq であることを調べ、さらに term 上の型を次と `conv` 比較する（`src/kernel/quotient.rs:200-249`）。

\[
\begin{aligned}
Eq.&\{u\} : \Pi(A:\mathrm{Sort}\ u), A\to A\to Prop,\\
Eq.refl.&\{u\} : \Pi(A:\mathrm{Sort}\ u)(a:A), Eq.\{u\}\ A\ a\ a.
\end{aligned}
\]

native は `Eq` の `Declar::Ind` と 1 universe・1 ctor、Eq の所望型、その唯一 ctor の 1 universe と所望型を検査する（`src/checker/quot.rs:35-73`）。こちらは metadata の `num_params=2`・`num_indices=1` や ctor 名そのものは直接比較せず、宣言種・構造と defeq で縛る実装である。

#### 11.3 許可する 4 signature

`R A = A → A → Prop`、`Q = Quot.{u} A r` と略すと、以下である（生成: `src/kernel/quotient.rs:76-127`、native 照合: `src/checker/quot.rs:75-162`）。

```text
Quot.{u}
  : Π (A : Sort u) (r : A → A → Prop), Sort u

Quot.mk.{u}
  : Π (A : Sort u) (r : A → A → Prop) (a : A), Quot.{u} A r

Quot.lift.{u,v}
  : Π (A : Sort u) (r : A → A → Prop)
      (B : Sort v) (f : A → B)
      (h : Π a b, r a b → Eq.{v} B (f a) (f b))
      (q : Quot.{u} A r),
    B

Quot.ind.{u}
  : Π (A : Sort u) (r : A → A → Prop)
      (motive : Quot.{u} A r → Prop)
      (minor : Π a, motive (Quot.mk.{u} A r a))
      (q : Quot.{u} A r),
    motive q
```

`Quot` に限り、戻り値が `Sort u` の通常形に加え、**`Sort (max 1 u)` の lifted 形**も許可する。native は lifted を先に試し、一致すれば即成功、そうでなければ通常形を作って比較する。reference は通常形を先、lifted を第二候補とする。それ以外の種で universe 数や signature が違えば拒否する。

---

### 12. quotient reduction の全分岐

引数位置は `src/term/names.rs:1-10` で定数化されている。

```text
function_index = 3       -- lift の f、ind の minor
Quot.mk arity = 3        -- A, r, a
lift major index = 5     -- q
ind  major index = 4     -- q
```

`reduce_rec` は recursor より先に quotient eliminator の可能性を調べる。ただし `quot_major`/`quotient_eliminator` は名前だけでなく、対象が検証済み `Declar::Quot`/quotient set の member であることを要求する（`src/checker/env.rs:78-88`、`src/kernel/quotient.rs:251-264`）。

#### 12.1 成功条件と reduct

1. head が検証済み `Quot.lift` または `Quot.ind`。
2. application に major までの引数がある（なければ stuck）。
3. major を WHNF/eval した結果が、**正確に 3 引数の `Quot.mk A r a`**。
4. そうなら、`args[function_index] a` に切り替え、major より後ろの余剰引数を再適用する。

すなわち lift では `f a`、ind では `minor a`。関手性証明 `h` や relation 等は reduction の結果に必要ない。`Quot.mk` の不足・過剰 application、別 head、neutral major、major 不足はいずれも reduction しない。

- term core：`src/checker/whnf.rs:241-267`。WHNF 結果が App であり、`num_args == 3` と head `Quot.mk` を確認して `f a` と余剰引数を作る。
- value core：`src/value_checker/whnf.rs:245-273`。同条件を value の neutral head/args で確認する。
- reference evaluator：`src/kernel/eval/reduce.rs:318-335`。major を `unfold=true` で評価し、value head/mk arity を確認。pending stack を必要な所まで truncate して `a` を積み直すことで、同じく余剰引数を保存する。

#### 12.2 dependency 側の quotient 補完

native → reference 変換で quotient declaration は `ExportDependency::Quotient { kind: type|ctor|lift|ind }` に変換し、4 名以外なら `invalid quotient dependency`（`src/checker/inductive.rs:314-340`）。依存走査で quotient を見つけた場合、Eq に加えて、その位置より前の `Quot`/`Quot.mk` も依存候補へ足す。これは signature に現れない検証・処理上の前提を reference 環境にそろえるためである（同ファイル 209-227 行）。

---

### 13. エラー・rollback・scope に関する実装上の要点

主な rejection は、実装のどの不変条件に対応するかが明確に分かれている。

| 領域 | 代表的なエラー |
|---|---|
| block 境界・重複 | `malformed inductive block`, `empty inductive block`, `duplicate inductive declaration name`, `DUPLICATE_NAME` |
| type/mutual | `inconsistent mutual inductive parameters`, `incorrect inductive index count`, `inductive type does not end in a sort`, `mutual inductive universe mismatch` |
| ctor | `missing constructor`, `extraneous constructor`, `incorrect constructor metadata`, `incorrect constructor field count`, `invalid constructor return type`, `constructor returns the wrong inductive type` |
| universe | `constructor field universe exceeds inductive universe`, `incorrect recursor universe parameters`, `invalid large elimination from proposition` |
| positivity | `negative inductive occurrence`, `invalid recursive inductive occurrence` |
| nested | `nested inductive parameters contain constructor-local variables`, `invalid nested mutual family`, `nested inductive universe mismatch`, `incorrect nested inductive count`, `unsaturated nested auxiliary application` |
| recursor | `missing recursor`, `incorrect recursor metadata`, `incorrect recursor type`, `incorrect recursor rule count`, `incorrect recursor rule metadata`, `incorrect recursor computation rule` |
| flags | `invalid inductive flags: members disagree/isImpredicative/isK/hasProjections/hasEta/hasLargeElim/nested isK/nested hasProjections` |
| quotient | `invalid quotient kind`, `missing quotient primitive`（reference は `missing validated quotient primitive`）, `incorrect quotient primitive signature`, Eq に関する各 rejection |

reference 展開の 100,000 fuel 枯渇は `Budget::NestedExpansion` であり、入力の rejection と resource decline を混同しない。reference bridge の `Error::Rejected` は `declaration validation: ...` として rejection、他の error は `validation: ...` の unsupported に変換される（`src/checker/inductive.rs:261-280`）。

依存関係も soundness の一部である。block 全員の型・unfoldable body・rec rule rhs を root に、Expr pointer を seen key として走査し、inductive member の依存はブロック開始へ畳む。`index >= target.end` は `inductive dependency is out of scope`、block 内部参照だけは例外的に許す（`src/checker/inductive.rs:148-232`）。

bridge 用 Convert は、`NamePtr → JSON name string`、`LevelPtr → KernelLevel`、`ExprPtr → Shared<KernelExpr>` を cache し、bridged expression cache が 65,536 件を超えたら新しい Convert に交換する（同ファイル 28、235-258、351-443 行）。`ExportSession` は検証済み declaration index を保持し、8,192 件超または target が前回以下ならリセット。新規 dependency は target より前で未登録であることを確認し、失敗時は何もかも破棄して warm shared reference env を partial-state のまま使わない（`src/kernel/export_validation.rs:86-145`）。

長期 content cache の単位も「1 declaration または帰納ブロック全体」で、key には type/ctor/rec の全 metadata、`num_nested`、isRec/isReflexive、3.2 flags、全 rec rule の ctor・nfields・rhs が入る（`src/cache/key.rs:1-2,348-402`）。

---

### 14. 再実装時に守るべき順序の要約

1. **ブロック・予約名・scope を先に確定**し、type/ctor/rec の連続区間、重複、unsafe、参照 limit を作る。
2. **共通 parameter telescope を一度開き**、以後は同じ locals を消費する。parameter 名・数だけでなく domain の defeq を見る。
3. **nested は特殊化前の型を保存・必要に応じ検査**し、外側 application 優先で発見する。key は `container + levels + nested parameters`、1 occurrence で container の相互 family 全員を追加する。
4. **通常 block と同じ shape/positivity/universe 検査を拡張 family へ適用**する。戻り値・recursive field の family application 判定を共通化する。
5. **元 type と全 aux を一つの recursor algebra に載せる**。全 motive、全 minor、owner ごとの index+major、owner の ctor だけの rule、という対応を崩さない。
6. **elimination universe と flags を決めてから**再帰子型・計算規則を作る。minor は fields 全部→IH 全部の順。規則は prefix+fields+recursive calls の順。
7. **生成期待値と actual を数・順序・metadata・型・rhs の順に照合**し、失敗時は一時型・aux を含めて rollback する。
8. **reduction は major index を metadata から一意に計算**し、通常 ctor、Nat/String、K、structure eta、stuck、over-application の順漏れをなくす。K は major を評価せず型比較を先に行う。
9. **quotient は名前でなく検証状態で gate**し、正確な `Quot.mk` 3 引数 major だけ `f a`/`minor a` にする。
10. **cache key に universe と文脈・canonical major を含め**、limit 後退・失敗・別ブロックで scope 外参照を再利用しない。nested restoration の pointer memo は binder 依存置換を検出したら必ず open 版へ切り替える。

### 15. コード内の検証材料

実行はしていないが、以下の source test/fixture が上記分岐を直接カバーしている。

- `tests/inductive.rs:74-86`：二種類の negative occurrence。
- 同 89-110：偽造 computation rule・rule 順序。
- 同 138-158：Prop からの不正 large elimination と、正しい small 版。
- 同 160-198：早期・後期失敗双方の rollback。
- 同 382-411：indexed recursor、K が neutral proof で reduction すること、別 index では stuck なこと。
- 同 413-452：高階 recursive field の IH と recursive call。
- `tests/export.rs:350-368`：91 declarations の nested export、ctor/rec 配列を逆順にしても宣言順 metadata から再構成。
- 同 380-431：nested rec の型・全 metadata・全 rule の mutation。
- 同 433-503：nested parameter の負の出現と constructor-local。
- `tests/fixtures/Nested.lean:1-58`：List nesting、二重 List、複数 enclosing params、nested 先 mutual、indexed nesting、高階 field。
- `tests/fixtures/Mutual.lean:1-9`：Tree/Forest の相互再帰。
- `tests/fixtures/Primitives.lean:10-15`：Nat rec literal と Quot.lift computation。
- `src/kernel/inductive/nested.rs` 内 tests：無関係 shared domain の identity 維持、nested 失敗時 rollback、aux 名の非公開。
- `src/kernel/quotient.rs` 内 test：axiom の Eq では quotient を受理しない。

## nano-lean の primitive reduction・projection・専用最適化

調査対象は `reference/nano-lean` の現行ソース（crate version 0.4.4）である。以下では、単に「多倍長整数で計算する」だけではなく、**どの名前を、いつ、どの順で捕まえ、native reduction を断った後に何をするか**まで再現できるよう記す。ファイル名・行番号はすべて同リポジトリ内のものである。

### 1. まず押さえる三つの実装系

判定には三系統があり、主要な最適化を一つだけ真似しても全体は再現できない。

| 呼称 | 実装 | 役割・表現 |
|---|---|---|
| `reference` | `src/kernel/*`, `src/export/*` | `unbound` 上の reference kernel。`Expr::Nat` / `Expr::Str` と NbE evaluator を持つ。 |
| `fast` / term core | `src/checker/*` | intern 済み arena syntax (`ExprPtr`) を直接 WHNF する。 |
| `value` / value core | `src/value_checker/*` | 評価値 `V = &Val`、closure、hash-consing、hot rule、projection memo を持つ主戦力。 |

三者を束ねるのは `src/verdict.rs:82-159`。`nl-fast` は既定で value core を選び、`--term-core` で term core を選ぶ（`src/fast.rs:104-110`）。arena 不足時の再検査経路は `src/value_checker/session.rs:96-174` と後述の通り条件分けされる。以後、算術そのものは term/value 共有の `src/checker/nat.rs` に集約されている点が重要である。

### 2. Nat primitive の正確なサポート範囲

#### 2.1 native 対象は 15 個だけ

現行の対象は次の **15 個**であり、これ以外を名前だけで native 化してはいけない（`src/term/name.rs:40-77`, `src/term/intern.rs:304-323`）。

- `Nat.succ`（一引数）
- `Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.pow`
- `Nat.mod`, `Nat.div`, `Nat.gcd`
- `Nat.beq`, `Nat.ble`
- `Nat.land`, `Nat.lor`, `Nat.xor`
- `Nat.shiftLeft`, `Nat.shiftRight`

reference 側にも独立した同じ 15 個の表があり、arity もここで管理される（`src/kernel/primitive.rs:93-132`）。新しい term/value core では、import 時に `Names::build` が構造化 Name を一度だけ引き、`NameNode.nat: AtomicU8` に `NatRed` tag を仕込む。hot loop で `"Nat.add"` の文字列比較や hash をやり直さない設計である（`src/term/name.rs:55-108`, `src/term/intern.rs:256-323`）。

**`Nat.log2` は native ではない。** CHANGELOG 0.4.4 の “Unfold `Nat.log2` like Lean's kernel” が現行方針で、実装表にも `NatRed` にも存在しない。`tests/fixtures/nat-log2-not-native.ndjson` は `Nat.log2 = id` に対して `Nat.log2 8 = 8` を普通の delta reduction で受け、対応する bad fixture は三コアとも拒否する（同 `.verdict`）。これは「Lean にある全 Nat 関数を盲進で特別扱いしない」ための重要な負の仕様である。

#### 2.2 演算意味と resource guard

中心は `nat::unary` / `nat::binary`（`src/checker/nat.rs:18-77`）で、結果は `NatValue::Nat(BigUint)` か `NatValue::Bool(bool)`。reference の `NatOp::apply` も同じ意味を独自に実装する（`src/kernel/primitive.rs:146-176`）。

| 演算 | 実装仕様 |
|---|---|
| `succ x` | `x + 1` を新しい literal にする。 |
| `add`, `mul` | 多倍長の加算・乗算。 |
| `sub x y` | `x > y` なら `x-y`、それ以外は 0。reference は `x >= y` と `else` に分けるが結果は同じ飽和減算。 |
| `div x 0` | 0。それ以外は商。 |
| `mod x 0` | `x` 自身。それ以外は剰余。 |
| `gcd` | `num_integer::Integer::gcd`。`gcd 0 0 = 0`。 |
| `beq`, `ble` | それぞれ `==`, `<=`。結果を `Bool.true` / `Bool.false` 定数へ戻す。 |
| `land`, `lor`, `xor` | 多倍長整数のビットごとの AND/OR/XOR。 |
| `shiftRight x y` | `y` が `u64` に入れば `x >> y`、入らないほど大きければ即 0。 |
| `shiftLeft 0 y` | **`y` の大きさを見る前に 0**。これは巨大 shift count でも成立する専用分岐。 |
| `shiftLeft x y` (`x != 0`) | `y <= 2^24` の場合のみ native で `x << y`。 |
| `pow x y` | `y <= 2^24` かつ `x.bits() * y <= 2^26` の場合のみ native。乗算は saturating で上限判定する。 |

上限は `BIG_EXP = 1 << 24 = 16,777,216`、`MAX_RESULT_BITS = 1 << 26 = 67,108,864` bits（`src/checker/nat.rs:7-8`, `src/kernel/primitive.rs:14-15`）。**guard を超えたとき `None` を返し、native 計算を「断る」のであって、その時点で型検査を拒否したり 0 に丸めたりしない。** 後段で定義本体を unfold する。したがって、一般の resource budget による構造的計算に落ちて初めて unsupported/timeout になりうる。`0^0 = 1`、巨大 index の右 shift、zero-left-shift なども個別に必要である。

#### 2.3 primitive を発動させる条件と WHNF の順序

term/value の `reduce_nat` はほぼ同じである（`src/checker/whnf.rs:451-511`, `src/value_checker/whnf.rs:469-518`）。

1. head が `NatRed` tag 付き定数で、spine の引数数が 1 か 2 であること。
2. 1 引数なら `Nat.succ` のみ、2 引数ならそれ以外のみを受け付ける。余剰適用・部分適用はここでは還元しない。
3. 各 operand を `whnf` し、`NatLit` または引数なし `Nat.zero` のみ数値として受け取る。一般の `Nat.succ (...)` chain をここで全部展開しない。
4. 全 operand が数値なら算術を実行し、そうでなければ `None`。guard 超過も `None`。

WHNF 本体の順序は、最適化の再現で特に重要である（term: `src/checker/whnf.rs:130-180`; value: `src/value_checker/whnf.rs:77-128`）。

```
t1 = whnf_core(t)       # beta / zeta / projection / recursor / quotient, ただし通常 delta は別
if reduce_nat(t1) succeeds:
    return its literal/Bool result
if t1 unfolds by delta:
    t = unfolded form; repeat
else:
    return t1
```

つまり **literal native reduction は delta unfold より先**である。operand が neutral の場合や巨大 pow/shift を断った場合だけ本体へ進む。また、`whnf` は経路 `path` を持ち、到達した最終値を途中の全 node の `whnf_cache` に記録する。`whnf_core_cache` / `whnf_cache` / `unfold_cache` は別物で、term core では declaration ごとに消す（`src/checker/mod.rs:175-192,270-337`）。

reference evaluator でも `Const` 処理で **先に native arity/literal を試し、成功しなければ `unfold && d.value` で本体へ進む**（`src/kernel/eval/reduce.rs:163-221`）。こちらは universe levels が空で、arity がちょうど pending arguments と一致することまではっきり検査する。

conversion の lazy delta 内でも、左右それぞれについて `reduce_nat` を delta ordering の前に試す。ただし term core は `!t.has_local() && !s.has_local()`、value core は `!t.open && !s.open` の closed pair に限る（`src/checker/defeq.rs:363-382`, `src/value_checker/conv.rs:507-526`）。一方、通常 WHNF では open expression の中でも両 operand が literal へ帰着すれば native reduction を行う。CHANGELOG の “Reduce Nat ops on open terms” はこの区別と併せて読む必要がある。

### 3. Nat / String literal と constructor の往復

#### 3.1 Nat は「一段の successor」にしか変換しない

recursor が major に Nat literal を受けたとき、

- `0` → `Nat.zero`
- `n > 0` → `Nat.succ (NatLit (n-1))`

という **一段だけの constructor 形**を作って iota reduction する（`src/checker/whnf.rs:420-427`, `src/value_checker/whnf.rs:419-426`; reference は `src/kernel/primitive.rs:201-207`）。これにより `Nat.rec ... 1000000000` のような式で最初から 10 億個の `succ` を作らない。各 iota step の後、残りの predecessor はまた literal のまま扱える。

definitional equality では、literal 同士を直接比較する他、`offset` が次の二つの形を successor とみなす（`src/checker/defeq.rs:333-360`, `src/value_checker/conv.rs:475-504`）。

- `Nat.zero` または数値 0
- `Nat.succ x` または正の `NatLit n`（pred は `NatLit (n-1)`）

これを lazy delta の先頭で再帰的に比較するので、`NatLit 2 = Nat.succ (Nat.succ Nat.zero)` を unary 全展開せず逐次 pred で確かめられる。reference semantic conversion の `nat_eq` も同じ反復を持つ（`src/kernel/eval/check/conv.rs:212-235`）。一方、単なる WHNF は NatLit と `Nat.zero` 以外の successor chain を numeric operand として吸収しない、という層の違いを保つこと。

#### 3.2 String は Unicode scalar value の List へ展開する

String literal を constructor へ直す規則は三コア共通である（term `src/checker/whnf.rs:429-449`; value `src/value_checker/whnf.rs:449-467`; reference `src/kernel/primitive.rs:225-237`）。

```
String.ofList
  (List.cons.{0} Char (Char.ofNat cp0)
    (... (List.nil.{0} Char)))
```

Rust の `s.chars().rev()` で逆順に畳むので、各 `cp` は **UTF-8 byte ではなく Unicode scalar value (`char as u32`)** である。List の universe level は 0、element type は `Char`。対応する builtin が欠けていれば単に偽装せず `missing builtin constant` になる。文字列の正規化（NFC 等）は一切しない。

String literal 同士の equality は直接文字列比較でよいが、literal と `String.ofList ...` の比較は lazy delta・eta 等の後の `string_expand` で上記 constructor へ展開して再帰比較する（`src/checker/defeq.rs:529-547`, `src/value_checker/conv.rs:656-678`）。projection や recursor の major が String literal の場合も、その場で this constructor へ変えてから処理する。`Aé水🦀\0` の code point 列 `[65,233,27700,129408,0]` と、合成文字 `é` と `e + U+0301` が等しくないことは `tests/primitives.rs:160-221` で固定されている。

#### 3.3 literal の型も信用しすぎない

NatLit / StrLit の型推論は、単に型 `Nat` / `String` を返すだけでなく、それぞれの定数の型が `Sort 1`、すなわち Lean の `Type` であると definitional equality で確かめる（reference `src/kernel/primitive.rs:192-199`; term `src/checker/mod.rs:543-551`; value `src/value_checker/infer.rs:36-45`）。`Nat : Prop` のような環境では literal を受け付けない（`tests/primitives.rs:149-158`）。

import 時には、現存する予約名について universe parameter 数と型 shape を検査する（新しい core は `src/import/primitives.rs:77-133` を `src/import/importer.rs:968-978` から呼ぶ）。対象は 15 演算だけでなく、`Nat`, `Nat.zero/succ`, `Bool(.true/.false)`, `Char.ofNat`, `String.ofList`, `List.{u}`, `List.nil/cons` を含む。reference は同じ 27 名前を `RESERVED` として、JSON 風 encoded name (`["Nat","add"]`) にも対応して検査する（`src/kernel/primitive.rs:17-91`; 呼出し `src/kernel.rs:84-92`）。

**ここで保証するのは想定した型だけで、本体の意味正当性ではない。** この非対称が後述の信頼境界そのものである。

#### 3.4 literal-major recursor の cache key

term core は recursor の major を WHNF・必要なら literal constructor 化した後、全引数を複写した `canonical` の major だけを置き換え、`(recursor名, universe levels, canonical全引数)` を `rec_cache` の key にする。rule・universe arity を検査して RHS を構築できた成功結果だけを cache する（`src/checker/whnf.rs:269-328`; key 型は `src/checker/mod.rs:151-153`）。 major が変われば当然 key も変わり、別 constructor/rule の結果を流用しない。

value core は application 単位の同種 cache ではなく、instantiate 済み rule RHS を `(recursor名, rule index, universe levels)` で `Tables::rules` に保持する（`src/value_checker/whnf.rs:315-330`; table 定義 `src/value_checker/tables.rs:108-112`）。hot definition の評価済み body と rule derive 状態は `(definition名, universe levels)` の `Tables::delta` に置く。reference evaluator も declaration instance は `head_id`、universe 置換済み RHS は `(head_id, rule_index)` に cache する（`src/kernel/eval/reduce.rs:171-185,287-292`）。したがって、どの層で共有するかまで含めると、単純な「recursor 結果を式で memoize」にはならない。

#### 3.5 Bool/proof・使用されない引数の shortcut

primitive 周辺の defeq には、算術以外の early exit もある。右辺が裸の `Bool.true` で左辺が closed の場合、左辺を WHNF して同じく裸の `Bool.true` なら即等しいと返す。Nat.beq/ble の結果に限らずこの判定が先に入る（`src/checker/defeq.rs:206-217`, `src/value_checker/conv.rs:245-259`）。逆に NatLit/StrLit は `statically_not_proof` とみなし、proof irrelevance のための余計な type inference を避ける。

同じ head/arity の application を比較する probe は、definition body で使用されない引数を省く。value core はさらに Prop の領域に渡す引数を relevant mask から外し、その mask を `(head名, 引数数)` で cache する（`src/value_checker/conv.rs:389-450`）。失敗・probe budget 切れを論理的な不等として確定 cache せず、後段の delta/eta に移るのは Nat/projection と同じ不変条件である。`reduction.lean` の `ignore 1 = ignore 2` と、より高コストな `erasedCostly = erasedOne` がこの動作を固定し、`micro/irrelevance` は別 proof の大量引数を比較しない workload になっている。

### 4. 多倍長 Nat 専用の性能設計

#### 4.1 long-by-short の疎な schoolbook multiplication

新しい core は `Nat.mul` を無条件に `num_bigint` の `x * y` に任せていない（`src/checker/nat.rs:80-123`）。

1. bits が大きい方を long `l`、小さい方を short `s` にする。
2. 双方を `u64` limb 列とみて、`sn = 0`、`sn > 32`、`ln < 256` のいずれかなら通常の `x * y` にフォールバック。
3. `SHORT_LIMBS=32` 以内の short と、`LONG_LIMBS=256` 以上の long の場合だけ専用経路へ入る。
4. short は固定長 `[u64; 32]` に集め、long の各 limb `xi` について **zero limb は乗算自体を skip** する。
5. 結果は base-2^32 の `Vec<u32>` に置き、`mac` が `u128` で `a + xi*sj + carry` を行う。short との乗算後は繰り上がりが残る limb だけを進め、carry が 0 になった時点で打ち切る。
6. 最後に `BigUint::new(out)` で正規化する。

狙いは、巨大でも疎なリテラルを持つ乗算で zero limb の仕事を避けることである。通常の小さな積にこの経路を使わない点も重要である。

#### 4.2 Nat hash と arena 内単一化

専用 `nat::hash` は小さな Nat を 1 個の `u64` limb（なければ 0）と定数 `K=0x9e3779b97f4a7c15` から即計算する。2 limb 以上は `hash_wide` へ進み、`num_bigint::Hash` が渡す byte 列を **8 レーンの独立した u64 accumulator** で混ぜ、8-byte block ごとに rotate/multiply する（`src/checker/nat.rs:125-173`）。最後に長さも fold し、全入力を一度に処理する。

value core の `Vc::nat` は、この hash を probe に使うが、**衝突時まで含めて実際の `BigUint` 等値性を必ず比較する**（`src/value_checker/whnf.rs:428-447`）。hash 一致だけで既存 literal を返してはいけない。miss 時だけ arena に Nat と `Val` を確保し、`Tables::nats: HashTable<(u64,V)>` に登録する。`nat_req` と `b_nat` で vstats から要求数・概算 byte 数を測れる（`src/value_checker/stats.rs:80-110,168-202`）。

Nat の実体は bump arena とは別に `Vec<Box<BigUint>>` で持ち、Vec の再配置で参照が動かないようにする。byte 勘定には `BigUint` 本体と使用 limb を含め、arena reset で必ず解放する（`src/term/arena.rs:12-75`, regression test 同 `:90-112`）。入力・構築式の両方で `Dag.nats` / `Ctx::nat` の hash-consing を通る（`src/term/intern.rs:38-44,193-199`, `src/term/ctx.rs:95-101`）。

#### 4.3 hot derived rule は Nat backed definition に掛けない

value core は hot definition を 32 回の unfold で derived reduction rule に変える仕組みを持つが、`nat_backed` が true なら derive しない（`src/value_checker/whnf.rs:16-26,167-224`; rule derive 本体 `src/value_checker/derive.rs:12-82`）。

対象は primitive 自体と、その直下の `Name::Str` / `Name::Num`（`Nat.add.match_1` のような auxiliary）である。理由は、closed literal は native extension に任せ、derived rule が unary/structural 算術をやり直して body を硬直させるのを防ぐため。また rule 探索中に、open な Nat primitive head が現れたら `opaque_nat` として unfold を打ち切る（`whnf.rs:112-119`）。逆に derived rule の guard は Nat literal を `zero` / `succ predecessor`、String literal を `String.ofList` として扱える（`src/value_checker/derive.rs:246-285`）。「derive は速いから全て掛ける」実装にするとここが再現できない。

### 5. Projection reduction と型安全

#### 5.1 通常の投影還元

term/value の `reduce_proj` は、次の順で処理する（`src/checker/whnf.rs:222-238`, `src/value_checker/whnf.rs:228-243`）。

1. structure expression を `whnf` する。ここで delta も許す。
2. String literal なら `String.ofList` 形へ展開し、さらに WHNF する。
3. 頭が constructor declaration なら、application spine の `num_params + idx` を返す。
4. そうでなければ stuck projection のまま。

取得には `.get(...)` を使い、範囲外は `None` なので panic しない。reference evaluator はより明示的に、constructor の inductive が projection の type name と一致、index が fields 内、完全に `num_params + num_fields` 個の引数があることを両方の fast path / quoted fallback で検査する（`src/kernel/eval/reduce.rs:129-161`）。

value core にはもう一段、評価時の即時最適化 `Vc::proj` がある。既に constructor value なら neutral projection を作らず直接 field value を返し、それ以外だけ `Head::Proj` を作る（`src/value_checker/eval.rs:550-559`）。Expr::Proj を評価する経路はこれを呼ぶ（同 `:244-248`）。Structure eta / substitution / type inference の中間に大量の stuck projection を作らない工夫である。

stuck projection 同士は、**type name と index の両方が一致した場合だけ** structure expression が defeq かを比較する（`src/checker/defeq.rs:259-273`, `src/value_checker/conv.rs:289-296,576-588`）。index だけや source だけを比較してはいけない。

#### 5.2 projection の型検査は reduction とは別に必要

新しい core の `projectable` は、単一 constructor・index なしの inductive で、flags があれば `PROJECTIONS` を要求する（`src/checker/env.rs:36-52`）。flags はさらに、単一 constructor・index なし・非 impredicative でなければ宣言自体を拒否する（`src/checker/native_inductive.rs:456-486`）。

投影の型は次の手順で求める（term `src/checker/mod.rs:580-637`; value `src/value_checker/infer.rs:98-141`）。

1. structure の型を求め、Prop かどうかを先に確かめてから WHNF する。
2. head が projection の `typeName` と一致する projectable structure で、parameter 数が正しいことを要求。
3. constructor type に parameters を instantiate し、target field まで Pi telescope を進める。
4. 依存する先行 field についてだけ、対応する projection を作って代入する。value core は `reads_arg` で不要な代入を `dummy` にする。term core も `body.nlb()` を見て不要なら body をそのまま進める。
5. 最後に target domain を返す。universe level 数不正、単一 constructor でない、field 不足などはすべて `invalid projection` / `projection of a non-structure` 等の rejection。

Prop の structure からは、取り出す field 自体が Prop の場合のみ投影を許す。さらに、後続の field の型計算に使う依存型の先行 field にも同じ制約を掛ける。`tests/fixtures/projection-prop.ndjson` は transported proposition から data を抜く例で、三コアとも拒否する（同 `.verdict`; 単体テスト `src/checker/tests.rs:284-287`）。

reference の `projection_ctor` / `infer_projection` も、同様に single constructor、typeName、field 範囲、parameter/index arity、Prop→data 禁止を個別に検査する（`src/kernel/inductive/reduce.rs:158-230`）。projection reduction の緩い fast path をそのまま型検査の代用にしない設計である。

#### 5.3 eta・lazy delta の中で投影を早く露出させる

recursor の major が structure-like なら、major を一度 WHNF してから constructor を探すだけではない。`eta_major` が **WHNF の前に**、中立的 major から

```
Ctor params (Proj ind 0 major) ... (Proj ind (num_fields-1) major)
```

を組み立てる（`src/checker/whnf.rs:269-359`, `src/value_checker/whnf.rs:275-363`）。既に literal か constructor head ならこの再構成を省く。型主導で constructor を復元する `expose_ctor_when_structure` は Prop を除外し、`expose_ctor_when_k` は major の型と constructor type を defeq で照合する。structure eta の defeq も右辺が完全 constructor application かを確認してから各 field projection を比較する（`src/checker/defeq.rs:501-527`, `src/value_checker/conv.rs:621-646`）。

argument probe には「projection は早く展開した方がよい」という専用経験則がある。

- term core: 8 nodes 以内・projection をたどると variable head に着く small body は `SMALL_PROBE_STEPS=32`、それ以外は 2048（`src/checker/defeq.rs:54-117`）。
- value core: `Hint::Regular` は 16384、その他（abbrev/projection など cheap head）は 1024（`src/value_checker/conv.rs:13-31,351-387`）。

probe 失敗や予算枯渇を不等号として確定せず delta unfold に戻す。`tests/fixtures/reduction.lean:5-9` の `direct = Nat.sub n 2^32` と `projected = subtraction.apply n 2^32` は、この順序の回帰入力である。誤って Nat.sub の構造計算を先にすると巨大 successor chain を歩くので、テストは probe budget 10,000 と arena 1 MiB 未満を条件に defeq を要求する（`src/checker/tests.rs:239-261`）。

#### 5.4 `eval_proj` / `infer_proj` は環境の射影であって Expr::Proj ではない

value core の特徴的な最適化に、環境を support で射影して open application の評価・型推論を再利用する cache がある。名前が紛らわしいが、structure projection の cache ではない（cache 定義 `src/value_checker/tables.rs:104-139`）。

| cache | key | 保存値・hit 条件 |
|---|---|---|
| `eval_closed` | `(ExprPtr, Sub)` | closed 式の値。 |
| `eval_memo` | `(ExprPtr, Sub, env.key())` | open 式も含む通常の全環境一致 hit。 |
| `eval_proj` | `(ExprPtr, Sub)` | `(old_env, value)` を保存。今の環境が式の参照 slot 全部で旧環境と一致すれば hit。direct-mapped lossy table。 |
| `infer_open` | `(ExprPtr, Sub, env.key())` | scoped type を mode ごとに保持。 |
| `infer_proj` | `(ExprPtr, Sub)` | `(old_env, Scoped{type,uparams}, mode)` を保存。support 一致・mode・universe scope を検査。 |

評価 hit は `projects → agree` で、旧・新環境をロックステップに一度ずつ進め、各読み出し slot の值 pointer が同じことを確かめる（`src/value_checker/eval.rs:139-176,269-278,706-745`）。命中したら通常の `(e,sub,current_env)` cache にも結果を複写し、次回は安い全環境 key で返す。support は 32-bit mask、広い場合はソート済み slot 列を merge し、256 slot を超えると exact support を諦める（同 `:629-704`）。

inference では cached mode が `Only` の結果を `Check` に流用せず、記録された universe parameter が現在 scope に含まれていなければ採用しない（`src/value_checker/infer.rs:370-400,526-553`）。この **cache key に足りない文脈を足さず、hit 時に必要な等価条件を検査する** 方針が健全性の核心である。

### 6. その他の関連専用最適化

#### 6.1 Nat let は head でだけ値を持つ local にする

`let d : Nat := expensive` の body で、closed literal folding が `expensive` を何度も強制しないため、Nat 型の let だけ特別に扱う（term `src/checker/contextual.rs:138-171`; value `src/value_checker/infer.rs:459-490`）。

- type check と let value の評価は普通に行う。
- body 上では、値を直接代入せず `let_vals` つき local / `Head::Local(_, ty, Some(value))` を束縛する。
- local は head 位置で WHNF になったときだけ value へ進み、body の型が抜けた後は zeta/substitution で値を戻す。
- 型が syntactically にちょうど `Nat` の場合に限りこの経路で、他の型や `Mode::Only` は普通に代入する。

fixture `tests/fixtures/let/nat-let-fold.ndjson` は `bits 20 0` を共有する let を含み、term core と value core の双方で受けることを `src/value_checker/tests.rs:111-133` が検査する。CHANGELOG にも “Keep `Nat` let values behind a local, as in Lean's kernel” とある。

#### 6.2 reference NbE の literal 保持 cache

reference evaluator の各 `Thunk` は `normal: [OnceCell<Value>; 2]` を持ち、`unfold=false/true` の結果を混ぜない（`src/kernel/eval.rs:15-26`; `src/kernel/eval/reduce.rs:26-44`）。closed・argumentless の Nat/Const normal form には canonical term id を与え、application cache の operand key に使う。

application cache key は

```
(head_id, [arg.key() ...], unfold)
```

であり、同じ数値へ評価された別 thunk を canonical key で出会わせる（`src/kernel/eval/reduce.rs:7-11,46-55`）。cache は現行と一世代前の `applications` / `old_applications` を持ち、現行が 524,288 件で入れ替える。探索時に残す application 状態は最大 256 個（`VISITED_LIMIT`）で、単なる全履歴の保存は避ける。引用時には、suspended な closure をばらす前に `normal[]` 上の closed Nat/Str を探して直接 literal を返す。こうしないと quotation が巨大な successor chain を作るとソースコメントにも明記してある（`src/kernel/eval/quote.rs:21-31`）。

さらに reference の evaluation session は、free local や現スコープに依存するとき再利用せず、再利用しても `next_term < 8192`, `next_frame < 16384`, applications 合計 `< 8192`, quoted `< 8192` の場合に限る（`src/kernel/eval.rs:102-140`）。weak intern table、二世代 node table、16,384 件上限の frame/value table などがあり、performance cache がグラフ全体を永久に生かさない構成になっている（同 `:185-342`）。unfold mode を分ける回帰テストは `src/kernel/eval/tests.rs:69-81`、cached 数値を引用するテストは同 `:95-115` である。

#### 6.3 application spine と export prepass の小さな特別扱い

value core は application 16 引数までは固定長の stack array、超過時だけ `SmallVec<[...; 32]>` を使う（`src/value_checker/eval.rs:20-21,183-216,290-310`）。constant head は identity substitution なら `Head::Const` のまま `neu` に渡し、不要な zero-arg value を挟まない（同 `:281-287`）。primitive が一般 application 上で動く前提の最適化である。

reference export の use-count prepass では、projection の `typeName` は expression reference ではないため `struct` だけを count する（`src/export/prepass.rs:19-24`）。これは `src/export/mod.rs:231-245` の専用テストで固定されており、Nat/String literal と quotient を含む fixture でも prepass と streaming が一致する（同 `:259-273`）。

### 7. テスト・fixtures の実際の守備範囲

#### 7.1 算術・literal の単体テスト

`tests/primitives.rs` は reference API を直接使い、次を網羅する。

| テスト | 内容 |
|---|---|
| `primitive_natural_operations_and_zero_divisors` (`:54-99`) | 全二項演算の代表値、飽和減算、`0^0`、div/mod by zero、`gcd 0 0`、bitwise、shift、`beq`/`ble`。 |
| `large_naturals_stay_exact_and_oversized_results_decline` (`:101-123`) | `2^128+1` 同士の正確な乗算、巨大 count の右 shift、巨大 count で pow/shiftLeft が native せず元の式に留まること。 |
| `natural_literals_compare_with_constructor_chains_and_neutral_terms` (`:126-146`) | literal↔`succ` chain、0、neutral successor とは等しくないこと、beta と closed literal。 |
| `literals_require_declared_well_formed_types` (`:149-158`) | 未宣言 Nat/String、Nat=Prop、Nat.add の型不正を拒否。 |
| `unicode_strings_compare_with_lists_of_codepoints` (`:160-221`) | 空文字、ASCII、2/3/4-byte 相当の文字、NUL、両方向 equality、Unicode 正規化をしないこと。 |

core syntax では、`tests/fixtures/core/primitive-names.ltc:1-15` が `Nat.add`, `Nat.ble`, `String`, `List.cons`, `Nat.mul` の予約名の型違反を順に拒否し、最後に正しい `Nat.succ Nat.zero` を受ける。同 `.out` / `.verdict` が transcript と三コア結果を固定する。`tests/fixtures/core/stress.ltc:1-31` は大きな add、pow、共有を必要とする `twice`、let chain、proof irrelevance、Bool の large elimination を 1 ファイルで確認する。

#### 7.2 実 export fixture

| fixture | 意図 |
|---|---|
| `Primitives.lean` / `primitives.ndjson` | `huge=2^128+1` の `hugeAdd`、Nat literal major の `literalRec`、`Quot.lift` の reduction。計 35 declarations で reference export test も通し、結果を 1 だけ変えた forged literal を拒否する（`tests/export.rs:109-118`）。 |
| `nat-log2-not-native{,-bad}.ndjson` | native 対象外の `Nat.log2` が ordinary body unfold で扱われることと、不正な証明を native 仮定で受けないこと。良い方は三者 accepted、bad は三者 rejected の golden。 |
| `reduction.lean` / `.ndjson` | projection を先に露出する順序、unused argument の reduction を避ける `ignore`、probe exhaustion 後の fallback。 |
| `projection-prop.ndjson` | Prop を跨いだ projection による data 抽出を三者で拒否。 |
| `let/nat-let-fold.ndjson` | Nat let の共有、20 bit recursion を含む大 fixture。term/value equivalence と importer chunked scan の両方で使う（`src/import/mod.rs:451-475`）。 |
| `neutral.ndjson` | `n - 2048` のような neutral recursive major を繰り返し normalize しない回帰（`Neutral.lean:1-7`, `tests/export.rs:61-64`）。 |
| `fuzz/*.ndjson` | `value-nat-self-operand`, `term/value-infer-self-proj`, `proj-level-count`, `value-conv-self-bool` 等の malformed/self-referential 入力。`tests/cli.rs:249-267` が全ファイルを `nl-fast` に掛け、crash せず exit 1 で拒否することを要求する。 |
| `blean/primitives.blean` | NDJSON 版と import 統計・各宣言の accepted/rejected が完全一致すること（`tests/blean.rs:32-43`）。 |

Unicode 自体は `tests/export.rs:261-337` にもあり、JSON escape 経由で `String` 名と `Aé水🦀\0` literal を保ち、`Eq.refl` を受ける。malformed literal は ASCII 数字以外、空文字、符号、空白、小数、指数、別体系数字、非 string などを importer が拒否する（同 `:174-205`; reference parsing `src/export/check.rs:118-129`）。

#### 7.3 三コア equivalence、永続 session、mutation、メモ検査

- `tests/verdicts.rs:35-59` は root fixture と core syntax に対し、三コアの `.verdict` golden を比較する。`Verdicts::agree` は Internal を常に失敗、accepted/rejected の混在を失敗とする（`src/verdict.rs:57-63`）。resource unsupported の差を accepted/rejected と読み違えない。
- `tests/verdicts.rs:82-104` は Term/Value 両方について fresh session と cache を続ける persistent session が全 declaration で一致することを確認する。
- `src/value_checker/tests.rs:40-109` は fixtures を term core・one-shot value core・persistent value session の三経路で照合し、value core の Internal を別に禁止する。
- `tests/mutate.rs` は `ordinary`, `mutual`, `primitives` に operator sweep を掛ける。mutation generator は Nat/String ルートの定義を加速対象として body 展開対象から外し、literal は folded のまま保つ（`src/mutate/operators.rs:145-180`）。
- CI は各 root NDJSON に `--per-op 200` の mutation sweep を行い、official Lean kernel を oracle とする job も持つ（`.github/workflows/ci.yml:23-83`）。`forged-nat-add.ndjson` だけは、**literal folding と body unfolding が意図的に一致しない**ため除外する点まで設計の一部。
- `memocheck` feature は hit した項だけ bypass して full budget で再計算し、pointer equality または defeq を要求する。停止した再計算は反証とはみなさず、budget・probe・scope を復元する（`src/value_checker/memocheck.rs:11-52`; term 版 `src/checker/memocheck.rs`）。CI では `derivecheck`, `memocheck` 付き differential test も走る（`.github/workflows/ci.yml:23-32`）。

### 8. Benchmark の構成と読み方

#### 8.1 primitive/projection を直撃する micro benchmark

生成元は `benches/micro/gen.py` で、生成済み `.ltc` も commit されている。再現時は巨大な生成済み数値だけでなく、この generator の workload の形を見るのが重要である。

| bench | workload |
|---|---|
| `micro/literals` | native `Nat.add/mul/pow` を持つ環境で、`3^10000`, `3^30000`, `7^10000`, `7^30000` を大きな Nat literal と比較。さらに 200 件、`a=10^60+7i`, `b=10^58+13i` に対し `Nat.add (Nat.mul a b) (Nat.pow (i+2) 40)` と全結果を比較（`gen.py:87-103`）。 |
| `micro/recursor` | `plus` / `times` / `tri` は **加速されない名前**のため構造 recursion を実際に通す。literal major から 30/45/60 の積、60/90/120 の三角数を比較（同 `:67-85`）。 |
| `micro/delta` | 高さ 1000 の二つの definition tower、同/異なる高さ、引数側の `Nat.add 2 2` と tower の delta 比較（同 `:105-119`）。 |
| `micro/lets` | `x0...x2000` の Nat let chain と、型も let で作る依存 chain（同 `:121-136`）。 |
| `micro/eta` | 深さ 8 の nested `Prod` を投影で全再構築する structure eta 4 件と、200 段の function eta（同 `:138-168`）。 |
| `micro/church`, `micro/irrelevance` | それぞれ closure/beta、proof argument skip を測る。 |

`suite.toml` はこれらに repetition 20 を割り当てる。実 export では Init / Std の全宣言、Mathlib closure（`Fin.insertNth_apply_succAbove`, `Rat.instEncodable` 等）、String slice / Char / Int32 の Init closure、lean-kernel-arena の各 perf case もある（`benches/suite.toml:10-229`; 入力生成 `benches/fixtures.sh`）。「マイクロだけ速い」最適化と実環境の効きを分けて確認する構成である。

#### 8.2 測定手順そのもの

`benches/kernel.rs` は `Core::Value` と `Session` を使い、実際の `nl-fast -j 1` と同じ checking loop を回す（`:1-23,232-249`）。

- `kind=all`: 一つの session で全 declarations を順に処理。`kind=target`: 指定または最後の宣言を fresh session で処理。`kind=import`: decode のみ（`:55-78,256-311`）。
- import 以外はファイル decode を測定外に置き、benchmark では warm-up 1 回を入れる。`cargo test` 相当の smoke では micro だけを 1 回実行し、failure 数を検査する（`:381-430`）。
- arena は `bumpalo` 使用チャンクから、現チャンクの末尾で未使用の領域を除いた `used()` を各宣言前後で測り積算する（`:225-249`）。64 MiB を超えるか error なら session reset。
- instructions / cycles は各測定の最小、wall / user は中央値、arena は最初の結果を記録して全 rep で一致を `arena_stable` として報告する（`:282-307`）。
- OS の instruction/cycle 取得は macOS の `proc_pid_rusage` 実装だけで、`#[cfg(not(target_os="macos"))]` は `(0,0)` を返す（`:118-138`）。したがって Linux 等で `0` や `-` を本当の 0 instruction と解釈してはいけない。
- `--features vstats` で evals/applies/whnfs/unfolds/deq/probes/memo_hits を記録する（`:167-191`）。より詳細な `nat_req`, `b_nat`, `eproj_hit`, table footprint は `src/value_checker/stats.rs` にある。
- `benches/compare.py` は同一 harness・fixture で base revision と working tree を `A B B A` 順に繰り返し、base 側 spread を noise、arena 差を別で出す（`:1-16,119-171`）。`docs/BENCH.md` も instructions と arena bytes を主 signal とし、noise 内の wall 差を読まない方針である。
- `scripts/pgo.sh` は固定 SHA の Init export で training し、`-C target-cpu=native`, function alignment、 merged profile 付き release build を作る。benchmark と実配布性能を同一条件にしないなら、このビルド差も記録する必要がある。

#### 8.3 リポジトリに記録された関連結果（再測定値ではない）

CHANGELOG が残す最適化の定量値も、調整の優先順位を知る手掛かりになる。0.4.0 は巨大 Nat literal を一度だけ保存して memory を約半分にしたこと、wide hash の一回処理、zero limb skip を記録する（`CHANGELOG.md:50-58`）。0.3.2 は、cheap heads の probe 絞り込みで lazy projection が約 35%、疎な環境を保つ変更で shift cascade が約 40% 低コスト、rule substitution で Pi を intern したことによる深い List indexing の約 12 倍改善を報告する（同 `:73-88`）。これらは当該変更時の報告で、現在環境での独立した再現測定ではない。

なお README は全体像として Mathlib 718k declarations を 0 errors / 0 timeouts で検査できたとし、blean の全 Mathlib 検査で M5 `-j 1` 57.4 s（kernel check 53.5 s、peak 7.5 GB）、M5 `-j 10` 16.7 s、M4 Max `-j 14` 11.85 s を掲げる（`README.md:77-99`）。この数字には import や並列処理など kernel primitive 以外の要因も入るため、primitive 単体の性能とは分けて扱う必要がある。

### 9. 信頼境界・拒否/unsupported の境界

#### 9.1 最大の境界は「予約名の本体を信じる」こと

`docs/TRUST.md:1-16` が明示する通り、全 checker は `Nat` / `String` の算術を **名前で**拡張する。import は予約名の型を検査するが、既定ではその本体が本物か照合しない。つまり

```
def Nat.add (_ _ : Nat) : Nat := 0
```

は型だけ見れば許され、`Nat.add 2 2` が literal folding で 0 になる。`tests/fixtures/ForgedNatAdd.lean` はこれを使って `False` を作り、対応 `forged-nat-add.ndjson` は**三者とも accepted が golden**である。これは bug の見落としではなく、Lean kernel と同じ trusted-primitive モデルであると文書も fixture も明記する。

このため、native の正当性を「`Nat.add` の型が正しかった」だけで主張してはいけない。信頼しない input を扱う場合は次の `--prelude` が必須である。

#### 9.2 `--prelude` による構造比較

`nl-fast --prelude init.blean FILE.blean` は `import::check_prelude` を呼ぶ（`src/fast.rs:89-100`, `src/import/mod.rs:355-358`）。実装は `src/import/prelude.rs:177-210`。

1. 特殊名テーブルに現れる target 側 primitive と trusted reference 側の対応名を pair にする。reference に無いものはここで拒否。
2. 各名前の型と定義本体に現れる定数を todo queue に積み、**名前から到達できる closure を再帰的に比較**する。
3. Name は prefix と Str/Num segment まで、Level / Expr は構造ごとに比較。 Nat/Str literal、Proj の typeName+index+struct も含む。
4. definition は reducibility hint と body も比較する。inductive は `(num_params, num_indices, num_nested, is_rec, is_reflexive)`・`all`・constructor 名、constructor は `(cidx, num_params, num_fields)`・所属 inductive、recursor は `(num_params, num_indices, num_motives, num_minors, is_k)`・`all`・各 rule の `nfields`/ctor/RHS を比較する。axiom/quot/theorem/opaque は kind と型を比較し、Theorem/Opaque body は unfold しないので型のみ、という方針が冒頭コメントにもある（`src/import/prelude.rs:120-175`）。
5. memo set は `(target NamePtr, reference NamePtr)`, `(target ExprPtr, reference ExprPtr)` で、name/expression 比較の循環を抑え、queued set は traversal の二重 enqueue を防ぐ。
6. 型や対象が違えば `X differs from the trusted prelude`、存在しなければ `X is not in the trusted prelude`。

trusted export は **対象と同じ toolchain から作る**。`tests/cli.rs:199-216` は正規の `prelude/nat-add.ndjson` を渡せば forged Nat.add を exit 1 で拒否し、正規ファイル自身は受理することを検査する。`--axioms` はまた別の境界で、許可リスト外の axiom を拒否する（`src/import/mod.rs:360-369`）。

#### 9.3 disk cache も trusted input

`--cache` は再検査を省く最適化だが、証明の独立した保管場所ではない（`src/cache/mod.rs:1-8`）。

- cache 対象は definition/theorem/opaque で、inductive block は一 unit として hash する。unit key は tag 付き構造を BLAKE3 で hash し、参照する unit key を含むため dependency closure 全体を覆う（`src/cache/key.rs:1-11,35-74`）。
- environment key は、名前によって native/quotient 等に参照される全特殊名の有無と unit key/offset を含める（同 `:76-94`）。だから正規 Nat.add で作った cache は forged Nat.add に hit しない。`tests/cache.rs:91-104` がこれを固定する。
- section tag は `MAGIC || package version + source hash || term/value core || environment key` の BLAKE3（`src/cache/mod.rs:16-64`）。別 checker や別 core の section を混ぜない。
- それでも **ファイルに記録された key を accepted と信じる**という設計であり、外部が rejected declaration の key を書き込めば通常 run は成功する。`--cache-audit` だけが全 declaration を再検査して記録との矛盾を見つける（`tests/cache.rs:119-145`; `docs/TRUST.md:16`）。

#### 9.4 入力表現と resource 上限

- Nat literal は空でない ASCII 数字列だけ。新しい importer は `2^16=65,536` 数字を超えると `natural literal too long` の **unsupported** で拒否する。これは decimal parse が quadratic だからで、巨大 ID による過剰確保と同様に importer の防衛である（`src/import/importer.rs:275-280,738-751`）。reference parser 側には同じ 65,536 桁 cap はないため、core 間の入力域差として扱う。
- projection index は `u16` に収まる必要があり、超過は `projection index too large` の unsupported（同 `:728-736`）。
- native pow/shift の limit は Lean 互換の reduction fallback であり、declaration の直ちなる reject とは別。一方、general work / arena / stack exhaustion は `Declined(Exhausted(...))`、すなわち verdict 上 unsupported になる。
- `nl-fast` の既定は 200,000,000 steps、4096 MiB arena、session 64 MiB、worker stack 256 MiB。library 側 `Limits::default` は 100,000,000 steps / 256 MiB なので、test/library と CLI の既定を混同しない（`src/fast.rs:20-30,108-115`; `src/checker/mod.rs:31-41`）。
- arena 再試行は rejection や work exhaustion を元に戻さず、残り step budget を引き継ぐ。term core 起点の一般 fallback は `!native_only && !store.flagged` の arena 不足に限る。value `Session` も `native_only || store.flagged` では `check_existing_only` による再検査を行い、いずれも失敗後に別証明をでっち上げない（`src/checker/mod.rs:81-108`, `src/value_checker/session.rs:37-43,96-174`; 回帰 `src/checker/tests.rs:396-454`）。
- 必要な builtin がない、型が違う、projection が安全でない、malformed literal は rejection/unsupported と folding による accepted を明確に分ける。resource や対象外構文の失敗を「等しい/等しくない」の論理判定として memoize しない（`src/checker/defeq.rs:54-92`, `src/value_checker/tables.rs:141-153`）。

### 10. 再現実装で欠かせない順序と不変条件の一覧

最後に、別実装へ移植する際の短い検査リストをまとめる。

1. **対象名を表で閉じる。** 15 演算だけを native にし、`Nat.log2` を含まない。String/Char は `String.ofList (List Char)` 表現に必要な constructor で、任意 String 関数を native にしない。
2. **WHNF core → native Nat の順を守る。** 数値にならない・guard 超過なら `None` で本体 unfold に戻る。native guard を算術エラーや false に変えない。
3. **operand は WHNF 後の NatLit か裸 Nat.zero。** 演算は正確な arity でのみ発動し、`beq`/`ble` だけ Bool constructor を返す。
4. **div/mod/sub の 0、飽和、right shift huge、zero-left-shift、pow の bit cap を全部実装する。** BigUint の hash 衝突では必ず実値を比較する。
5. **recursor major は NatLit を一段の `succ pred`、StrLit を `String.ofList` に変換する。** 巨大 unary chain を一気には作らない。
6. **literal direct equality、pred offset、String expansion は lazy delta の中に置く。** Unicode scalar value 列で、NFC 等は行わない。
7. **projection は structure を WHNF して `num_params + idx` を取る。** ただし型検査で typeName・単一 constructor/flags・arity・universe・Prop 制約も独立に検査する。
8. **projection/eta を Nat の高コスト構造計算より先に露出する。** `eta_major`、small/cheap probe、direct `Vc::proj` の順序を捨てると `PhaseTwo.projected` のようなケースが事実上停止する。
9. **cache key は式だけにしない。** unfold mode、environment、level substitution、mode、universe scope、必要に応じて support を区別する。`eval_proj` は support 一致を検査し、`infer Only` を `Check` に流用しない。
10. **persistent cache の寿命を宣言 scope に合わせる。** value memo epoch と arena epoch、進行方向 index、失敗時破棄を守る。reference では `normal[unfold]` と application key の unfold bool を分ける。
11. **Nat let を単なる zeta 一括置換にしない。** body 上は local で持ち、head WHNF でだけ値を開く。
12. **信頼設定を結果に残す。** 型検査だけでは primitive body は未検証。信頼しない export には prelude を既定で使い、disk cache は checker だけが書き込める場所に置き、必要なら audit する。

この構成によって、巨大 literal が unary にならないこと、projection/recursor が過剰に delta しないこと、cache が別文脈の結果を盗まないこと、trusted primitive 以外の証明力を暗に足さないことを同時に満たせる。

## nano-lean: CLI・公開 API・並列実行・依存グラフ・入出力・計測・構築

対象は `reference/nano-lean`、crate version **0.4.4**。本稿は実行系・外部インターフェースを対象とし、型検査アルゴリズムそのものには立ち入らない。以下の行番号は調査時点のソースを指す。

### 1. 実行系の全体像

4 つの独立したバイナリがあり、役割が明確に分かれている（`README.md:8-17`、`Cargo.toml:1-5`）。

| バイナリ | 役割 | 主実装 |
|---|---|---|
| `nl-fast` | NDJSON/blean/olean を読み、値 core（既定）または項 coreをマルチスレッドで実行 | `src/bin/nl-fast.rs`, `src/fast.rs`, `src/import/`, `src/reorder.rs`, `src/cache/` |
| `nl-ref` | 小さな参照 kernel の単体実行、NDJSON の逐次検査、複数プロセスによる分割検査、core 言語から NDJSON への出力 | `src/bin/nl-ref.rs`, `src/export/`, `src/parallel.rs`, `src/emit.rs` |
| `nl-watch` | Lake プロジェクトを監視・再構築し、変更モジュールを再読込みして高速検査 | `src/bin/nl-watch.rs` |
| `nl-mutate` | 正規 export を 1 箇所ずつ改変し、reference/term/value と外部 oracle の判定差を検出・縮小 | `src/bin/nl-mutate.rs`, `src/mutate/`, `src/verdict.rs` |

実行パスは大きく次の順序である。

```text
nl-fast
  引数・nano-lean.toml
    -> NDJSON/blean/olean を完全に Store へ decode
    -> primitive/prelude/axiom admission
    -> module view の import 範囲を記録
    -> 任意の依存近接 reorder
    -> 検査対象 index 列・cache key 準備
    -> 動的 chunk のマルチスレッド検査
    -> cache 保存・集計・exit status

nl-ref --export-parallel
  coordinator + 同じ nl-ref の JOBS 個の子プロセス
    -> 各子が入力全体を読み、入力 SHA-256 と全構文を検証
    -> inductive/quotient は各子が検査
    -> 通常宣言は ordinal % JOBS の担当のみ型検査、非担当は環境へ登録
    -> 全 shard の digest/count/report が一致した時だけ checked
```

重要なのは、**fast 側の並列処理は依存タスクの ready queue ではない**ことである。全宣言は検査前に `Store` に構築済みで、`indices` の順序を動的に分割する。依存グラフは実行の待ち合わせではなく、cache key の依存閉包と、隣接検査による局所性向上の reorder に使う（`src/fast.rs:218-300`、`src/reorder.rs:1-133`）。全体検査なら不正な依存先自身も別の job で失敗するため、全体の verdict は損なわれない。一方、`--declaration` 等で絞った場合は選ばれた宣言（および必要な block）以外は検査されない。

### 2. CLI

#### 2.1 `nl-fast`

構文は `nl-fast [OPTIONS] [FILE|-]`。`FILE` 省略または `-` は stdin、`--olean` とは競合する。全 option の定義は `src/bin/nl-fast.rs:21-94`、設定のマージは同 `:111-156`。

| Option | 意味・既定値 |
|---|---|
| `--olean MODULES` | カンマ区切りの root module とその import を `LEAN_PATH` 上の `.olean` から読む。export ファイルの代わりになる |
| `--config FILE` | 指定なしなら cwd の `nano-lean.toml` を存在する場合だけ読む |
| `-j, --threads N` | 検査 worker。1..=1024、既定 1 |
| `--import-threads N` | NDJSON import 専用の総スレッド数。1..=1024。詳細は後述 |
| `--declaration NAME` | この宣言だけを選ぶ |
| `--only FILE` | 1 行 1 名の一覧に含まれる宣言だけを選ぶ。前後空白を trim、空行を捨てる |
| `--limit N` | 上記 filter と import 除外の後、先頭 N 個だけを検査。指定時は reorder を自動的に無効化 |
| `--steps N` | 宣言ごとの work budget。既定 200,000,000 |
| `--arena-mib MIB` | 宣言ごとの arena budget。既定 4096 MiB |
| `--session-mib MIB` | session arena がこの確保量を超えたら table を破棄。既定 64 MiB |
| `--table-bits N` | 全 lossy memo table を最大 `2^N` slot に制限。N=10..=16。キャッシュ局所性と再計算の trade-off |
| `--no-reorder` | export 順で検査 |
| `--check-imports` | module view の import も検査。既定は import を既に検査済みのものとして除外 |
| `--import-only` | import、admission、import 境界確定・reorder まで行って終了。kernel 検査はしない |
| `--trace` | 宣言ごとの開始・終了、時間、arena、cache hit を stderr に出す。通常の進捗表示は隠す |
| `-q, --quiet` | 失敗と最終集計中心の出力 |
| `--fallback` | arena 枯渇時に arena を reset し、残余 step で項 core へ fallback することを許す |
| `--term-core` | 主検査を値 core ではなく項 core にする |
| `--prelude FILE` | 名前で特別扱いする primitive の構造・依存閉包を trusted export と比較 |
| `--axioms NAMES` | カンマ区切りの axiom 許可リスト。リスト外を宣言したら拒否 |
| `--cache FILE` | 以前受理した def/theorem/opaque を skip し、新規受理を記録 |
| `--no-cache` | config 中の cache を今回だけ無効化。`--cache` と競合 |
| `--cache-audit` | cache hit でも再検査し、実際には reject されるものを検出 |

filter の細部も再現上重要である（`src/bin/nl-fast.rs:250-299`）。

* `--declaration` と `--only` を同時指定した検査条件は AND である。olean の依存 cone を読むための target 列は両者から作る。
* 該当が 0 件なら `requested declaration not found`、exit 2。
* filter で選んだ宣言が inductive block の member なら `Block.start` に置き換える。複数 member による隣接重複は `dedup` する。
* `Store.own > 0` の view では、reorder 前に import 宣言名を保存し、reorder 後に `decl_idx` を引き直して除外 bitmap を作り直す。したがって reorder で import/own 境界を単純な prefix index とみなしてはいけない。
* import 時間などを表示しない quiet でも、kernel の失敗は stdout、最終集計は stderr に出る。

#### 2.2 設定ファイル

`Config` は `#[serde(deny_unknown_fields)]` で、未知 key はエラー。設定項目は `threads`, `import_threads`, `steps`, `arena_mib`, `session_mib`, `table_bits`, `fallback`, `term_core`, `prelude`, `axioms`, `cache`, `cache_audit`（`src/fast.rs:36-51`）。CLI は Option 値を優先し、bool は CLI flag と config を OR する。`prelude`, `axioms`, `cache` は CLI 値があれば置き換える。config の `fallback=true` / `term_core=true` / `cache_audit=true` を CLI で false に戻す汎用 flag はなく、cache だけ `--no-cache` がある（`src/bin/nl-fast.rs:118-139`）。

`Config::load` の処理順は以下（`src/fast.rs:55-91`）。

1. 明示 path または既定 `nano-lean.toml` を読む。明示ファイルの読込失敗は常にエラー、暗黙ファイルは NotFound のみ無視。
2. TOML deserialize。未知 field を拒否。
3. `threads` / `import_threads` は 1..=1024、`table_bits` は 10..=16 を再検証。
4. `prelude` と `cache` は設定ファイルの parent directory に join して相対解決。

`Config::limits()` の crate 既定は 200M step・4096 MiB で、`checker::Limits::default()` の 100M step・256 MiB とは別物である（`src/fast.rs:107-112`、`src/checker/mod.rs:28-40`）。`nl-mutate` は後者を使う。

#### 2.3 `nl-ref`

`--export`, `--export-stream`, `--export-parallel`, `--export-shard`, `--emit` は mode group で相互排他（`src/bin/nl-ref.rs:16-50`）。

| 使用形 | 意味 |
|---|---|
| `nl-ref [FILE.ltc|-]` | core 言語 script を 1 つの `Environment` で逐次実行し、各結果を stdout に出力。path 省略は stdin |
| `nl-ref --export FILE.ndjson` | ファイルを 2 pass で読み、reference kernel が全宣言を逐次検査。結果は 1 行 JSON |
| `nl-ref --export-stream FILE.ndjson` | 単一 pass の streaming API で検査。stdin を直接受けるモードではない |
| `nl-ref --export-parallel JOBS [--memory-mib MIB] FILE.ndjson` | JOBS=1..=64 の子プロセスで検査。memory 既定 2048 MiB。ファイル引数が必須 |
| `nl-ref --export-shard FILE INDEX JOBS` | 内部 worker モードで help 非表示。1 shard の JSON を返す |
| `nl-ref --emit FILE.ltc` | 宣言を NDJSON として stdout に書く |

通常 script のコマンドは `axiom`, `def`, `theorem`, `inductive`, `init_quot`, `infer`, `check`, `eval`, `equal`（`src/parser.rs:238-308`）。`parser::run` は parse/execute の最初のエラーで止まり、エラーに 1-origin の `command N` を付ける。一方 `parser::declarations` は各 command の `execute` 結果を `.ok()` で捨てて続行し、query を出力せず、submitted 宣言だけを返す（`src/parser.rs:309-326`）。したがって **`--emit` は `nl-ref FILE` の全命令成功を前提としない**点も含めて再現する必要がある。inductive complete が失敗した場合も、その incomplete block を submitted に積んでからエラーになる（`src/parser.rs:261-269`）。

#### 2.4 `nl-watch`

`nl-watch MODULE... [-j N] [--build CMD]`。module は 1 個以上必須、`--build` 未指定なら文字列 `lake build MODULES...` を `sh -c` で実行する（`src/bin/nl-watch.rs:29-39,222-242`）。

* thread 既定は CLI > config > `available_parallelism()`。`Checks` は quiet モードで作り、cache path は config の `cache` があればそれ、なければ `.lake/nano-lean.accepted`。
* 起動時に一度だけ `lake env printenv` し、`LEAN_PATH` と `LEAN_SYSROOT/lib/lean` を search path にする。後の cycle では初期は `Env::open(search, roots, threads)`、2 回目以降は保持した `olean_export::Env::reload()` を使う（`src/bin/nl-watch.rs:245-294,301-319`）。
* cwd を再帰監視する。監視対象は、隠し path component を含まない `.lean` または basename `lakefile.toml` / `lake-manifest.json`。50 ms polling、変更後 100 ms debounce（同 `:18-22,46-74,188-205,330-354`）。
* build/check 中に変更があれば job を独自 process group ごと SIGTERM、3 秒待っても終わらなければ SIGKILL。check は共有 `AtomicBool` で停止し、完了済み受理結果を cache へ保存する。
* 子 stdout/stderr は pipe を同時に drain し、それぞれ末尾 64 KiB だけ保持。超過バイト数・read error も表示する。画面を clear して状態と出力を出す（同 `:77-186`）。
* 検査エラーや build 失敗は watch loop を止めず次の変更を待つ。初期化不能は `nl-watch: ...` で exit 2。SIGINT/SIGTERM は loop を終了する。

#### 2.5 `nl-mutate`

`nl-mutate [--seed N] [--per-op N] [--op NAME] [--out DIR] [--oracle PROGRAM] FILE.ndjson`（`src/bin/nl-mutate.rs:17-39`）。既定 seed=0、operator ごとに最大 50 mutant。operator は kebab-case で `loose-bvar`, `dangling-ref`, `duplicate-decl`, `inductive-count`, `inductive-flag`, `unsafe`, `reorder`, `drop-decl`, `swap-decls`, `retarget-expr`, `unfold`, `level-op`, `nat-literal`, `hints`, `thm-to-def`, `quot-axiom`（`src/mutate/operators.rs:10-27`）。

処理は次の通り（`src/bin/nl-mutate.rs:116-217`）。

1. NDJSON を `Vec<Value>` に読み、reference/項 fast/値 fast の baseline を計算。internal error、または accept/reject の対立があれば中止。
2. baseline 時間の 10 倍 + 1 秒を通常 mutant の時間 budget とする。外部 oracle timeout はその 10 倍。
3. 全候補を作ってから、seed 付き SplitMix64 系 RNG で超過分を `swap_remove` して間引く。
4. 各 mutant を 3 checker で実行し、判定 signature（A/R/U/I の 3 文字）を集計。`Same` 指定の性能専用 mutation で時間超過も finding とする。
5. `--out` 指定時、baseline signature・oracle 受理・mutant signature/finding 理由を保ったまま、非 pinned 宣言の削除と dead-line compaction を fixpoint まで反復し、stand-alone NDJSON を保存。

外部 oracle は一時ファイル path を唯一の引数として起動し、exit 0=accept、1=reject、その他・起動/実行エラー・timeout=不明。baseline を accept しない oracle は以降使わない。Lean が unsafe を許す等の policy 差があるため `unsafe`, `inductive-count`, `inductive-flag` では oracle accept による差を finding にせず、oracle reject と nano-lean accept の差だけを見る（`src/bin/nl-mutate.rs:41-88`）。finding 1 件以上で exit 1、0 件で 0、入力・baseline・縮小結果の書込エラーも 1。

### 3. Rust 公開 API

#### 3.1 crate root と主要 entry point

`src/lib.rs:1-23` で公開されるのは `cache`, `checker`, `emit`, `export`, `fast`, `import`, `kernel`, `level`, `mutate`, `parallel`, `parser`, `reorder`, `syntax`, `term`, `value_checker`, `verdict`。`error`, `lexer`, `resource`, `schema` は private だが、`kernel::{Environment, Error}` と `resource::Budget` は root re-export、`ExportError`, `FORMAT_VERSION` は `export` から re-export される。`profile` は feature 時だけの private module。

外部から再現・組込みに使う中心的 API は以下。

* `kernel::Environment`: `new`, `axiom`, `define`, `declare`, `declare_theorem`, `infer`, `check`, `normalize`, `def_eq`。`declare` は重複宣言・universe parameter・型・値をチェックしてから登録し、`transparent=false` の value は環境に保持せず opaque にする。script 向け reference kernel は各 `Checker` に独立した 100M fuel を持つ（`src/kernel.rs:58-178,211-224`）。
* `parser`: `parse_expr`, `run`, `session`, `declarations`。`session` は parse error だけを外側の `Err` とし、各 command の `Result<String, Error>` を Vec で返す。
* `emit::ndjson(&[Declaration]) -> Result<String, Error>`: core AST 宣言列を format 3.1.0 の NDJSON に変換。
* `import`: `import`, `import_with`, `import_reader`, `import_bytes`, `olean`, `from_env`, `check_prelude`, `check_axioms`。返り値の `Store<'a>` は呼出側が所有する `Arena` より長生きできない（`src/import/mod.rs:26-39,210-275,281-375`）。
* `checker`: `Limits { steps, arena_bytes }`, `Core::{Term,Value}`, `CheckPath::{Primary,Fallback}`, `check_declaration`, `check_with_adapter`。`Core::check` は persistent `Session` と `Adapter` を受け取る（`src/checker/mod.rs:28-103`）。
* `fast`: `Config`, `Checks`, `DEFAULT_STEPS`, `DEFAULT_ARENA_MIB`, `DEFAULT_SESSION_MIB`, `MAX_THREADS`, `TABLE_BITS`, `CONFIG`。`Checks::run(&Store, &[u32], Option<&Cache>, &AtomicBool) -> usize` が CLI と watch の共通 engine、`Checks::open_cache` が key 準備である。
* `export`: `check_export(BufRead + Send)`, `check_export_file`, `check_export_file_shard`。`ExportReport`, `ShardReport`, `Report`, `Trace`, `ExportError`, `FORMAT_VERSION` が公開データ形式。
* `parallel::run(path, jobs, memory_mib) -> Result<Report, String>`: 子プロセス coordinator を library から直接呼べる。
* `reorder::reorder(&mut Store) -> bool`: 後述の依存近接 topological reorder。
* `cache::Cache`: `open`, `lookup`, `record`, `save`、`hits`, `audit`。32 byte key 型も公開。
* `value_checker`: `Session`, `BRIDGED`, `cap_tables`。`Session::{new,arena,arena_mut,reset}` を公開し、宣言検査は `Core::check` 経由で行う。feature `vstats` では `TOTAL`, `RESETS`, `report`、さらに `Checker` 側の counter も見える。
* `verdict`: `Verdict`, `Verdicts`, `check`, `each` で 3 実装を比較。`each` は失敗後も続行できるため、persistent session の事後状態も検査できる（`src/verdict.rs:91-151`）。
* `mutate`: `Operator`, `Mutant`, `Edit`, `Expect`, `Rng`, `mutants`, `parse`, `render`, `signature`, `finding`, `declined`, `shrink`, `check`、index table utilities。

`term` は arena/context/宣言/式/interner/level/name/ops/outcome/pointer を全て public module として露出する。特に `Store` は `declars`, `own`, `blocks`, `names`, `stats`, `deps`, `flagged` を公開し、`Deps { ends, decls, names }` が reorder 用の直接の依存記録である（`src/term/intern.rs:319-360`）。したがって単なる CLI の内部表現ではなく、embedder が同一 import/reorder/check pipeline を組める API になっている。

#### 3.2 エラーと resource の公開表現

`kernel::Error` は `Rejected`, `Unsupported`, `Exhausted(Budget)`, `ProbeExhausted`, `Internal`。`Budget` は `Work`, `Arena`, `Stack`, `Checking`, `NestedExpansion`, `UniverseComparison` で、各々固定の人間向け message を持つ（`src/kernel.rs:21-40`、`src/resource.rs:64-104`）。fast の `Failure` は semantic reject と decline（exhausted/unsupported）を区別し、通常の reject では retry しない（`src/term/outcome.rs:20-58`）。

深い再帰は caller stack をそのまま使わず、reference export は 64 MiB、fast worker・cache key・verdict は 256 MiB の専用 thread stack を使う。`stack_floor` は pthread の現在 stack 属性から下限を求め、1 MiB red zone（ただし stack size の半分まで）を残し、aarch64/x86_64 で SP を読んで尽きたか判定する（`src/resource.rs:1-62`、`src/export/mod.rs:9,167-220`、`src/fast.rs:26`）。arena reset ごとに epoch を変え、persistent state が reset 前の arena を指すことを防ぐ（`src/term/arena.rs:1-55`、`src/value_checker/session.rs:43-82`）。

### 4. 入力形式と decoding

#### 4.1 NDJSON の共通 model

format version 3.1.0、feature flag 付き 3.2.0、reference key `in`(name), `il`(level), `ie`(expr) を `src/schema.rs:1-53` が定義する。先頭行は `meta` だけの object でなければならず、空 export を拒否する。

* **fast importer** は 3.1.0 と 3.2.0 を受理（`src/import/json.rs:377-387`）。3.2.0 の inductive flags は `isImpredicative`, `isK`, `hasProjections`, `hasEta`, `hasLargeElim`（同 `:414-427`）。少なくとも 1 つ存在すれば `Store.flagged` になり、項 core fallback を禁じる。
* **reference exporter/checker** は `FORMAT_VERSION` との完全一致を要求するため 3.1.0 のみ。3.2.0 は `unsupported: export format version`（`src/export/mod.rs:55-58`、`src/export/check.rs:184-196`）。

name は anonymous=0 を暗黙に持ち、`{"in":id,"str":{"pre":...,"str":...}}` / `num` で構成。level は zero=0、`param`, `succ`, 2 項の `max`/`imax`。expr は `bvar`, `sort`, `const`, `app`, `lam`, `forallE`, `letE`, `mdata`, `proj`, `natVal`, `strVal`。`mdata` は payload を捨てて子への alias にする。宣言は `axiom`, `def`, `thm`, `opaque`, `quot`, `inductive`（`src/import/json.rs:16-181`、`src/export/check.rs:32-167`）。

全経路で duplicate index、unknown/forward reference、malformed entry、重複 universe parameter、重複宣言を拒否する。fast は index を `u32`、各種 count/projection/bvar を `u16` に制限し、超過や自然数 65,536 桁超は unsupported。Natural literal は空・非数字を invalid とする（`src/import/json.rs:430-455`、`src/import/importer.rs:650-753`）。

安全上の不完全 export を通さない規則も input layer にある。

* `def.safety` は `"safe"` のみ。`unsafe` / `partial` 定義や unsafe axiom/opaque/inductive member は invalid。
* group metadata `all` は自分自身を含み、重複を持たないこと。ただしこの metadata が forward reference を許すことはなく、name lookup が別途順序を強制する（`src/export/check.rs:376-405`、`src/import/json.rs:245-259`）。
* inductive record は types→constructors→recursors の順で `Store.declars` を flatten し、全 member 名に同じ `Block { start, types_end, ctors_end, end }` を対応付ける。empty types は拒否（`src/import/json.rs:292-327`）。
* quotient kind は `type`/`ctor`/`lift`/`ind` と予約名 `Quot`/`Quot.mk`/`Quot.lift`/`Quot.ind` が一致しなければならない（`src/import/json.rs:169-184`）。
* name-index table は no-forward-reference を強制するが、sparse な巨大 ID による過剰確保を防ぐため dense Vec と sparse `FxHashMap` を併用する。dense の hole は最大 65,536 または filled count を上限とし、duplicate は dense/sparse 双方で検査する（`src/import/importer.rs:296-371`）。
* import 終了時に quotient 予約名の種別、 reserved primitive の型 shape を検査する。後者は Nat 演算・Nat/Bool/Char/String/List の型と universe 数を名前で確認し、body は Lean と同様 trusted とする（`src/import/primitives.rs:1-8,76-134`）。

module view は `meta.view.imported` を読み、宣言 record を消費するたびに残数を減らして `Store.own` を更新する。終了時にも残っていれば invalid（`src/import/json.rs:16-23`、`src/import/importer.rs:904-960`）。

#### 4.2 ファイル・stdin・olean の分岐

`import_with` はファイルを開き、先頭 `MAGIC` なら blean、そうでなければ NDJSON として処理する（`src/import/mod.rs:26-39`）。

* blean ファイルは `mmap`、advice `Sequential` と `WillNeed`。decode 後、`Importer::finish` で store/table を完成させる前の memory peak を抑えるため map を先に drop する。mmap 中に外部が truncate すると SIGBUS になり得る precondition も明記されている（`src/import/blean.rs:378-391`）。
* NDJSON ファイルで `threads > 1` かつ 8 MiB 超なら並列 scan。そうでなければ `import_reader`。
* reader は既知 size が 32 MiB 以下なら serial。それ以外または未知/巨大入力は読込専用 thread 1 本を足し、16 MiB buffer・read-ahead 2 で decode と I/O wait を重ねる。改行で切れない末尾は次 buffer に持ち越し、buffer を再利用する（`src/import/mod.rs:210-279`）。
* stdin は先頭を `fill_buf` で sniff する。blean なら全体を Vec に読み `import_bytes`、NDJSON なら `import_reader(stdin, 0)`（`src/bin/nl-fast.rs:167-185`）。
* `--olean` は `olean_export::Env::load(search, roots)`。declaration filter があるときは `available_parallelism()` で `load_cone` し、target cone 以外の proof を decode しない。その後 `blean::Records` sink を通して file blean と同じ `Importer` に流す（`src/import/mod.rs:281-359`）。

CLI が import thread を自動選択する条件は、**検査 threads>1 かつファイル size>16 GiB のときだけ 2、それ以外は 1**。並列 import 時、指定 N は builder 1 + scanner N-1、さらに dependency recorder 1 本であり、検査 worker 数とは独立である。巨大入力以外は scanner を増やす instruction 増を避ける（`src/bin/nl-fast.rs:226-244`）。

#### 4.3 並列 NDJSON scanner と依存記録の pipeline

`import_lines` は 4 MiB chunk を positioned read する（`src/import/mod.rs:19-24,101-208`）。

1. scanner は atomic `next` から chunk 番号を取り、`read_exact_at` で独立に読み、`Batch::scan` で各行を軽量 parse する。
2. 到着順の結果を ordered map に置き、builder は必ず k=0,1,... の順に `take` する。builder から最大 `4*scanners` chunk 先までに制限し、用完了 buffer を返却する。
3. chunk 境界をまたぐ行は builder の `carry` で継ぎ、最後の不完全行も EOF 時に処理する。
4. builder が行を適用したイベント batch を bounded channel（先読み 4 batch）で別 recorder へ送り、dependency replay も builder の critical path から外す。
5. error 時は pipe close で scanner を止め、recorder を含む全 scoped thread を join してから結果を返す。

手書き scan は exporter が出す key 順・空白なし layout を厳密に pattern match し、合わない行だけ `serde_json` の general parser へ落とす。quote escape や leading-zero を fast path で扱わないのも general parser への fallback で正しさを保つ設計である（`src/import/scan.rs:211-318`、`src/import/importer.rs:399-428,720-753`）。dense な連続 `app` は専用の tight loop で処理し、16 行先の table slot、8 行先の open child node を aarch64 `prfm` / x86_64 `_mm_prefetch` で先読みする（`src/import/importer.rs:430-475,846-874`）。

#### 4.4 blean record の検証

`src/import/blean.rs:1-35` が `olean_export::blean::{MAGIC,sniff}` を使い、postcard `Record` tag を直接 decode する。tag は META=0、NAME_STR/NAME_NUM=1/2、SUCC/MAX/IMAX/PARAM=3..6、BVAR/SORT/CONST/APP/LAM/PI/LET/NAT/STR/PROJ/MDATA=7..17、DECL=18、END=19。

* name/level/expr ID は blean 内に毎回書かず、各 `Counts` を順に increment して割り当てる。
* META/DECL はほぼ同じ `Record` を一旦 NDJSON bytes に render し、NDJSON と同じ general validation を通す。その他は hot primitive を直接 `Importer` メソッドへ渡す。
* END は 12 byte の counts を postcard decode し、実際に割り当てた counts と一致し、ちょうど EOF であることを要求。META は先頭のみ、未知 tag・不正 varint/bool/UTF-8・ truncating input を拒否。
* exporter から直接受ける `Records` も最初の record/meta/end/順序を同じ不変条件で検査し、最初の error を `finish` まで保持する（`src/import/blean.rs:149-176,217-339`）。

### 5. export 出力

`emit::ndjson` は次の規則で構文 DAG を名前・level・expr へ flatten する（`src/emit.rs:11-153,265-288`）。

1. metadata 行を最初に置き、exporter name=`nano-lean`、version=Cargo package version、format=3.1.0。
2. name ID は anonymous=0、以降 1 から。dot の最後の成分を `u64` parse できれば numeric segment、それ以外は string segment として prefix を再帰出力。
3. level ID は zero=0、以降 1 から。natural level は succ 列へ展開。`HashMap<Level,id>` で再利用。
4. expr ID は 0 から。子を先に出してから自 node を出す。`Shared` pointer 単位の `shared` map に加え、JSON node の文字列表現を key とする structural `exprs` map でも重複排除する。
5. binder info は `default`、let の `nondep` は `false`、無名 binder は `x`。free variable は `open term` として reject。ind field は metadata と opaque definition height から算出した `{"regular":height}`、theorem には hints を付けない。
6. inductive member の `isUnsafe=false`、format 3.1.0 相当の `isReflexive` などを出力。quotient primitive も同じ writer で逐一出力する。
7. 各行を compact JSON として改行終端で連結する。

### 6. 依存グラフの記録と reorder

#### 6.1 import 時の依存記録

reorder 用の記録は必ず存在するわけではない。`Importer::new` は size hint が 0（未知）または 64 MiB 以上の入力だけ `track=true` とし、小さな入力は「十分速いので順序が問題にならない」として記録しない（`src/import/importer.rs:299-301,375-399`）。out-of-order summary、sparse expr table、record replay の破綻でも `deps=None` になり、reorder は何もしない（同 `:935-950`）。

record は単に「式が const 名を直接含む」だけでなく、**次の宣言がその式を使うことで到達する依存**まで含む（`src/import/importer.rs:55-81`）。

* expression id ごとに summary を 0、単一 declaration `j+1`、多数 `MANY | d` のいずれかで持つ。
* node 構築時に子 summary を join し、多数なら現在の declaration ordinal `d` を代表として畳む。後続の参照は代表 declaration への依存として記録し、その declaration 自身の依存を通じて残りへ到達する。
* const がまだ宣言前なら `pending` に name を保持し、宣言後なら `decl_idx` を記録。`stamp` で同一 declaration 内の重複 dependency を除く。
* 各 declaration の終わりに、`decls`, `names` の累積長を `ends` に追加する。したがって `Deps` はグラスではなく flat CSR 様の列で、per-declaration に独立した HashMap/HashSet を作らない。
* threaded import では builder が `LINE/CHILD/NODE/CONSTANT/UNDECLARED/HERE/FLUSH` の compact event を出し、recorder が scan 済み plain expression と event を replay する（`src/import/importer.rs:164-287`）。順序が崩れたら `broken` で記録を諦めるが、import/検査自体は継続する。

#### 6.2 `reorder` の正確なアルゴリズム

`src/reorder.rs:8-133` の手順は以下。目的は dependency 近くに declaration を置き、worker session table を温かく保つことで、直ちに依存を検査完了させるスケジューラではない。

1. `store.deps.take()`。なければ false。
2. inductive block は 1 unit とし、通常 declaration は 1 unit。`unit_of[declaration_index]` と `(start,end)` を作る。
3. `store.names.all()` にある builtin/primitive のうち最大 declaration unit + 1 を `pin` とする。**0..pin の unit は元の場所から動かさず**、それ以降だけ並べ替える。
4. 各 unit の import record から dependency unit を収集する。依存先が現在 unit より後ろなら false。name がまだ `decl_idx` を持たなければ false。unit 自身と pinned unit への依存を除き、sort+dedup する。
5. `deps` と `start` を作り、各 unit の `indeg`（依存 unit 数）、逆辺 `users` と `ustart` を counting sort で作る。
6. order に pinned unit をそのまま入れる。indeg 0 の movable unit を番号の降順に積み、stack の `pop` で初期は小さい番号から出す。
7. unit を 1 つ出すたび、user を逆向きに走査して indeg を減らし、0 になったものを ready stack へ積む。これは Kahn 法の deterministic stack 版で、heap ではない。
8. `order.len()==unit 数` を assert し、cycle は panic とする。正当な記録は backward-only なので cycle は入力ではなく内部不変条件違反の検出である。
9. unit を新しい順で flatten。各 `NamePtr.decl_idx` を再設定し、block の `types_end`, `ctors_end`, `end` を相対位置保ったまま移動し、新旧の全 member 名に新 `Block` を登録する。

**コメント上は「false なら store untouched」だが、実際は `deps` を最初に `take` している**。false でも `declars` と `blocks` の順は変えない一方、後で `reorder` を再試しても dependency record は残っていない。再現時にはこの 1 回消費型 API も含めるべきである（`src/reorder.rs:6-15,48-65`）。

成功後も全 unit が必ず依存直上に来るとは限らず、あくまで Kahn ready ordering による局所性ヒューリスティックである。builtin pin 部も移動しない。

### 7. fast checker の並列スケジューリング

#### 7.1 動的 chunk と worker 寿命

`Checks::run` は `workers = min(requested_threads, indices.len()).max(1)` とし、各 worker は 256 MiB stack、専用の `Session` と `Adapter` を持つ（`src/fast.rs:218-300`）。

```text
next = AtomicU32(0)
claim():
    left = n - next
    k = max(left / (4 * worker_count), 1)
    at = next.fetch_add(k)
    return at .. min(at+k,n) if at<n
```

各 worker は自分の claim range を消費し切ってから同じ式で次を claim する。最初は大きな chunk で atomic 回数を減らし、末尾は自然に小さくして load imbalance を抑える。lock-free だが Relaxed atomic だけで index の一意性を確保する。近傍宣言を同じ range/session に保つことで cache locality も狙う。

worker 内の 1 宣言の処理順は次の通り（`src/fast.rs:267-371`）。

1. 次 job の前に外部 stop を確認。
2. cache key を lazy 計算して lookup。hit で audit 無効なら検査を skip し、受理 key を保持、進捗を進める。
3. core を実行。前の accepted declaration の session arena 使用量が `arena_limit/16` を超え、arena 枯渇した場合だけ、session を reset して主 core をもう一度試す。これは `--fallback` とは別の、**温かい table が宣言を starvation させた場合の救済**である。
4. `--fallback` 有効なら、主 core 内部で arena 枯渇時に arena を reset し、使用済み step を差し引いた budget で `check_existing_only` の項 core を走らせる。reject や unsupported では retry しない。3.2.0 flags を持つ store ではこの fallback を禁止する（`src/checker/mod.rs:72-104`、`src/value_checker/session.rs:104-153`）。
5. 成功した受理 key を worker ローカル Vec に追加。audit 中の hit が reject なら専用メッセージと exit bit を記録。
6. `Fallback` を集計。trace なら elapsed と session arena を出す。
7. Term core、任意エラー、または `session.arena.allocated_bytes()>session_bytes` なら reset。値 core の成功かつ 64 MiB 以下なら session を維持。
8. 全失敗を集計し、最初の 30 件だけ `name status: reason` を stdout に出す。**失敗でも残りの job を継続する**。
9. 全 worker 終了時に `Cache::record` でローカル受理 key を共有 Vec へ一括 append する。

`Session` は成功時だけ durable tables/context を次の宣言へ引き継ぐ。再開条件は `last < idx` と local id<2^31 で、失敗時や reset 時は破棄する。state は arena epoch による assert で stale pointer 再開を防ぐ。過去の budget-bound failure は長寿命 cache に残さず、確立した等式・不等式だけを残す設計である（`src/value_checker/session.rs:29-69,112-153`、`src/value_checker/tables.rs:123-164`）。

lossy table は `table_bits` で一括上限を設定できる。値 core が名前で橋渡しした quotient/inductive/constructor/recursor は、値 core 利用時・非 quiet の最後に 4 個の counter として出る（`src/fast.rs:392-408`、`src/value_checker/session.rs:13-25`）。

#### 7.2 cache key と依存閉包

accepted store は `olean-export` 互換で、checker section 名は `nano-lean`。自身の section tag は次を BLAKE3 で hash した 32 byte（`src/cache/mod.rs:18-60`）。

```text
"NLCACHE1" || (package_version + " " + NL_SOURCE_HASH) || core("term"/"value") || environment_key
```

`environment_key` は checker が名前で参照する全 primitive path の有無、unit key、unit 内 offset を hash する。unit は通常 1 宣言、inductive は block 全体。unit key は自身の tagged structural encoding と、参照する先行 unit の key から作るため、**名前・型・body・universe・reducibility hint に加えて再帰的依存閉包の変更で無効化される**。unit 内定数は位置、先行定数は再帰 key として encode し、後方/未知名前を含む unit は key なし（`src/cache/key.rs:1-97,106-230`）。

`OnceLock<Option<Key>>` で worker 横断に 1 度だけ計算し、encoder buffer は mutex pool で使い回す。先行 unit のみを待つため相互待ち cycle を作らない。environment key は primitives の closure が大きいので 256 MiB stack で計算する。cache 対象は `Def`, `Thm`, `Opaque` だけで、その他は常時検査（`src/cache/key.rs:83-97`）。

accepted file は mmap し、対象 section の sorted keys を binary search。writer が rename 差替えを行うので mapping 中の inode は変わらないという前提である。保存時は新規 key と、必要なら旧 stored key を merge、sort、dedup。他 checker の section を保持し、自身の section を差し替える（`src/cache/mod.rs:62-143`）。

`nl-fast` では、filter/limit/interrupt 時に `keep=true` で旧 key も残す。無 filter の全体完了時は今回受理集合で自身 section を置き、reject や export から消えた旧 key を落とす（`src/bin/nl-fast.rs:301-313`）。cache が primitive の未宣言参照で作れない場合は警告して cache なしで続行する。

#### 7.3 import 後の allocator 調整

import が作った freed buffer を `mi_collect(true)` で OS に返す。その後、検査 threads<=16 では mimalloc の purge delay を無期限にして、以後の free ページを worker 内で再利用させる。17 以上では worker ごとに peak declaration 分が resident に残るため通常 purge を使う（`src/fast.rs:161-176`）。`nl-fast`, `nl-watch`, benchmark harness が同じ方針を採る。

### 8. reference export checker と複数プロセス並列化

#### 8.1 単一プロセスの 2 pass 最適化

`check_export_file` は `count_uses` でファイルを 1 pass 読み、`rewind` して検査 pass を行う。`check_export(reader)` は prepass なしの全 table 保持である（`src/export/mod.rs:167-220`）。

prepass は既知 record かつ expression ID が 0,1,2,... の密な場合だけ `Some(counts)` を返し、未知構文・object でない行・非対応 version では最適化を諦めて通常 parser に診断を任せる。expr child、宣言の type/value、inductive types/ctors/recs の type/rhs への参照数を数える。`mdata` と `proj` は構造 expr だけを辿る（`src/export/prepass.rs:8-112`）。

検査 pass では参照されるたび count を減らし、0 の expression を HashMap から即削除。さらに second pass でも expression ID と reference pattern が一致することを検査し、最後に全 count 0 を要求するため、prepass と本 pass の drift は invalid になる（`src/export/check.rs:430-476`）。この方式は reference kernel 全体の expression 生存域を局所化する代わりに、ファイル JSON を 2 度 parse する trade-off である。全 export 検査は 64 MiB stack thread 上で実行する。

`Trace` は宣言ごとに 1 行 JSON で、1-origin `line`, 単一時の `checked`, 全 import 済み `imported`, shard index, `assigned_checked`, kind, name を持つ（`src/export/mod.rs:145-163`、`src/export/check.rs:242-266`）。

#### 8.2 shard 内の検査分割

`check_export_file_shard(path, shard, workers)` は `0<=shard<workers` かつ workers>0 を要求し、raw 行 bytes（改行を含む）の SHA-256 を全 shard で計算する（`src/export/mod.rs:195-220`、`src/export/check.rs:478-497`）。

通常宣言（axiom/def/theorem/opaque）は `assigned = ordinary % workers == shard` で選ぶ。担当なら通常の `declare` / `declare_theorem` で完全検査し、非担当なら duplicate だけ確認して `assume_export_declaration` で型・値を環境へ登録する。したがって後続の担当宣言は非担当先を参照できるが、全 shard 成功を合流条件とすることで全宣言の検査を保証する。theorem の opaque ではない扱いや def transparency も serial と同じにする（`src/export/check.rs:405-428`、`src/kernel.rs:109-126`）。

inductive/quotient は shard 割りせず、**全 worker が検査**する。その結果、各 shard の `ExportReport {declarations,expressions,names,levels}` は全入力の count となり、coordinator は加算せず一致を要求する。`ShardReport` は shard,workers,assigned,ordinary,sha256,report を返す。

### 9. reference 並列 coordinator

`parallel::run` の制御は `src/parallel.rs:40-203`。

* `jobs=1..=64`, `memory_mib.checked_mul(MiB)` が正であること。開始時に coordinator自身の memory counter が読めることを確認してから spawn するため、非対応 OS では子なしで失敗する。
* `current_exe()` を `--export-shard path index jobs` で JOBS 個起動。stdin=null、stdout/stderr=pipe。stdout drain と stderr trace parser をそれぞれ別 thread にして pipe full deadlock を防ぐ。
* stdout の解析対象は先頭 1 MiB までで、残りも sink へ drain。正常終了でも `ShardChecked` 以外は error。非 0 child status は stderr ではなく保持した stdout を含む worker error になる。
* 20 ms ごとに memory を監視。Linux は親+全 live child の `/proc/PID/status` の VmRSS+VmSwap の和、macOS は `proc_pid_rusage` の physical footprint。合計が総 budget を超えたら全 worker を停止する。
* `Workers::Drop` が全残留 child に kill+wait するため、memory 超過・reader error・shard 不一致などでも子が取り残されない。
* 全 shard から回収後、SHA-256 が 64 桁 hex、全 digest が一致、shard/workers/ordinary/report が一致、`assigned == ordinary/jobs + (index<ordinary%jobs)` であることを検査。これで、同じ入力の全 partition が完全に戻ったことだけを checked とする（`src/parallel.rs:370-389`）。

`NANO_LEAN_PROGRESS=0` は進捗 off、それ以外の設定値は on。未設定では `GITHUB_ACTIONS=true` のときだけ on。on なら親が child に `NANO_LEAN_TRACE=1` を付け、10 秒ごとに時間・memory・完了 worker 数と各 worker の担当/読込数・現在名を stderr に出す。trace JSON は snapshot 用に消費して通常は再出力せず、利用者が元々 `NANO_LEAN_TRACE` を指定していれば全て転送する。最終検査結果 JSON は stdout のまま分離される（`src/parallel.rs:40-102,229-310`）。

モニタリング対象は「worker ごと」ではなく親を含む合計で、worker 単独の peak を取るものではない。

### 10. エラー表示と exit status

#### 10.1 共通の semantic 分類

`ExportError::{Invalid,Unsupported,Internal}` の exit code は 1,2,2。IO/JSON error は Invalid、kernel `Rejected` は Invalid、`Unsupported`/`Internal` は同名へ、`Exhausted`/`ProbeExhausted` は Unsupported へ変換する（`src/error.rs:1-70`）。line/record 文脈は 1-origin。`Report` は Invalid を `{"status":"rejected","reason":...}`、その他を `{"status":"unsupported","reason":...}` にし、成功を `checked` / `shard_checked` として compact JSON で表示する（`src/export/mod.rs:68-143`）。

#### 10.2 バイナリごとの挙動

| 状態 | stdout/stderr | exit |
|---|---|---:|
| `nl-fast` 全部または選択分が受理 | 進捗等は主に stderr | 0 |
| `nl-fast` いずれか semantic reject、または cache audit が recorded accept の reject を検出 | 最初 30 失敗を stdout、summary stderr | 1 |
| `nl-fast` unsupported/internal/exhausted | 同上 | 2 |
| `nl-fast` import error（IO を含む）、prelude/axiom拒否 | `println!("{e}")` で **stdout** | `ExportError` に従い 1/2 |
| `nl-fast` config/only list/cache open の初期化 error、選択 0 件 | stderr | 2 |
| `nl-fast` cache 指定時の停止 signal | 検査前/2 回目は即 `_exit(130)`。検査中 1 回目は現在の宣言を終えて停止、partial cache保存後 130 | 130 |
| `nl-ref` core script/emit の error | stderr `error: ...` | 1 |
| `nl-ref` checked/shard_checked | stdout JSON | 0 |
| `nl-ref` rejected/unsupported | stdout JSON | 1/2 |
| `nl-ref` parallel coordinator の error（budget, worker failure, digest 不一致等） | coordinator が `Report::Rejected` に変換して stdout JSON | 1 |
| `nl-mutate` 正常・finding なし | signature と summary stdout | 0 |
| `nl-mutate` finding・baseline不整合・入力/出力 error | finding stdout、初期 error 等 stderr | 1 |
| `nl-watch` 初期化不可 | stderr | 2 |

`nl-fast` は失敗ごとの bit を OR し、reject/audit を含めば最終 1、それ以外の失敗だけなら 2（`src/fast.rs:409-422`）。cache 保存自体の失敗は path 付きで stderr に出すが、検査の exit code を上書きしない（`src/bin/nl-fast.rs:307-312`）。

cache 指定時の signal handler は `CHECKING` と `STOP` だけを触り、async-signal-safe 以外の操作を handler 内でしない。cache なしではこの handler を install しない（`src/bin/nl-fast.rs:187-203,208-212`）。

### 11. 計測・可観測性・性能上の工夫

#### 11.1 CLI が出す時間・進捗・memory

* `nl-fast` は import+store 構築時間、arena allocated MiB、宣言/式/name/level 数を表示。cache key 構築を別に `cache keys ...`、検査全体を `experimental checks ... attempted/failures/fallbacks` として表示（`src/bin/nl-fast.rs:248-258`、`src/fast.rs:192-202,383-408`）。
* quiet では `ok|FAIL N declarations, H cached, F failed in T` とし、中断時は完了数/予定数を付ける。
* 非 quiet・TTY は indicatif progress bar。非 TTY は 10 秒ごとに checked/予定、rate、ETA、fail/fallback を独自 reporter が stderr に出す。trace または quiet では reporter を出さない（`src/fast.rs:226-266`）。
* `--trace` の `end` は declaration ごとの wall time と session arena。cache hit も識別できる。
* reference parallel は前章の memory/progress を持ち、memory budget が単なる宣言 budget ではなく OS から読む実測値である。

#### 11.2 feature による instrumentation

* `profile`: reference export API の先頭で thread-local stats を reset。`count` と `Span` を集め、終了時に `{"profile":{"counts":...,"inclusive_seconds":...,"total_seconds":...}}` を stderr の JSON 1 行で出す。時間は inclusive で、exclusive cost ではない（`src/profile.rs:1-45`）。
* `vstats`: eval/apply/whnf/unfold/memo hit/defeq 等の詳細 counter、byte/table footprint を持つ。さらに環境変数 **`NL_VSTATS` が存在する場合だけ**、宣言ごとの stats・arena・table・上位 15 unfold と、最終 total/native/legacy inductive block 時間を stderr に出す（`src/value_checker/stats.rs:96-99,132-209`、`src/fast.rs:402-408`）。feature だけで常時大量出力するわけではない。
* `derivecheck`, `memocheck` は検査用 feature で、release default には含まれない（`Cargo.toml:7-10`）。

#### 11.3 benchmark harness の測定方法

`benches/kernel.rs` は `nl-fast -j1` と同じ値 core/session reset 方針で測る（`benches/kernel.rs:1-46,241-258`）。

* 種別は `all`（import 済み全宣言を 1 session で順検査）、`target`（指定または最後の宣言を新しい session で検査）、`import`（decode のみ）。`.ltc` は毎回同じ emit 経路で NDJSON に変換してから import する。
* `Config::default().limits()` なので 200M/4 GiB。worker stack 256 MiB、session 64 MiB、allocator purge 無限も揃える。
* 本測定前に 1 回 warm-up。各 bench で最低 instruction と最低 cycle、wall/user CPU の中央値を採用。macOS の `rusage_info_v4` だけ instruction/cycle を取り、その他 OS は 0 表示。wall は `Instant`、user は `getrusage(RUSAGE_SELF)`（`benches/kernel.rs:118-159,288-306`）。
* arena は chunk 確保量ではなく、全旧 chunk + 現在 chunk 内使用分から正確な使用 bytes を算出し、全 repetition で一致するか `arena_stable` に記録。target でも import でも同じ尺度を使う（同 `:227-239`）。
* JSON は name,decls,failed,reps,instructions,cycles,user_ms,wall_ms,arena,arena_stable と任意の vstats を含む。`--save NAME` / `--baseline NAME` は `target/nl-bench/NAME.json`。`--list`, filter, `--reps` を持つ。

実行は `cargo bench --bench kernel`、`-- micro/` で部分実行、`--features vstats` で counter 追加。`cargo test` で bench target がコンパイルされるときは micro だけを 1 回検査し、full fixture がなくてもよい（`docs/BENCH.md:1-16`、`benches/kernel.rs:404-486`）。`benches/fixtures.sh` は Lean/Std/Mathlib closure・arena perf 入力を作成し、作れない fixture は skip する。

`benches/compare.py [BASE] [FILTER] [--reps N] [--rounds N]` は base revision を `git archive` し、base 側にも working tree の同じ harness/suite を使う。build 後 A B B A を指定 round 数だけ interleave し、各側の最良 wall と最小 instruction を比較、base 側 best-worst spread を noise floor とする。`.local/benchmark.lock` に PID と metadata を持つ lease で同時測定を防ぐ。第一 run の高い wall も最良値で除外する設計である（`benches/compare.py:1-12,100-171`）。

### 12. 構築方法と再現性

#### 12.1 通常 build

```sh
# 開発ビルド（4 binary）
cargo build --locked --bins

# 配布相当の最適化ビルド
cargo build --release --locked --bins

# git から install
cargo install --git https://github.com/sdiehl/nano-lean --locked
```

* Rust edition 2024、toolchain 1.97.1、components clippy/llvm-tools/rustfmt（`Cargo.toml:1-5`、`rust-toolchain.toml`）。`cargo run` の default-run は `nl-ref`。
* release は opt-level 3、fat LTO、codegen-units 1、overflow checks off、panic=abort。test は opt-level 3、overflow checks on（`Cargo.toml:46-57`）。
* `.cargo/config.toml` は全 function を 64 byte 境界へ align する `-C llvm-args=-align-all-functions=6` を全 build に渡す。hot loop の配置だけで Mathlib wall が約 2% 振れた観測を固定するためである。また `CFLAGS=-DMI_NO_GETENV` で mimalloc が option ごとに環境全体を scan する起動 cost を防ぐ。
* 主要依存は `olean-export 0.6.0`, `unbound`, `serde/serde_json`, `postcard`, `memmap2`, `memchr`, `blake3`, `sha2`, `bumpalo`, `mimalloc`, `indicatif`, `clap`, `toml`, `notify`, `libc`。build 時は `lalrpop` と `blake3`（`Cargo.toml:12-44`）。
* Nix flake は package output ではなく dev shell。rust-toolchain を読み、rust-src/rust-analyzer、pre-commit、Lean の elan、Python を揃える（`flake.nix:18-39`）。

#### 12.2 生成物と cache 無効化 fingerprint

`build.rs` は `source_hash()` 後に `lalrpop::process_root()` で parser を生成する（`build.rs:1-4`）。hash は次を含む。

1. `src/` の全ファイルを再帰列挙・path sort し、path 文字列と内容を hash。
2. `Cargo.toml`, `Cargo.lock`, `build.rs`, `.cargo/config.toml` の path と内容。
3. `rustc -vV` の出力。
4. sort した `CARGO_FEATURE_*`, `CARGO_CFG_*`, `PROFILE`, `OPT_LEVEL`, `DEBUG`, `TARGET`, `CARGO_ENCODED_RUSTFLAGS`。

これを `NL_SOURCE_HASH` として compile env に埋め、accepted cache の section tag に組み込む。checker に影響し得る source・dependency・compiler・feature/target/optimization が変われば cache を使わない設計で、手作業の cache version bump に依存しない（`build.rs:6-55`、`src/cache/mod.rs:20-23`）。

CI の build/validation recipe は rustfmt、全 target clippy、`cargo test --locked --all-targets`、doc test。release では verdict/mutate/CLI test、derivecheck/memocheck variant、fixture 全件の mutation sweep を行う（`.github/workflows/ci.yml:10-34`）。大規模 corpus workflow は pinned Lean/Mathlib/olean-export から export を再生成または cache restore し、coverage と SHA-256 を確認した後、`nl-fast`、blean全 core、prelude/axiom audit、条件付き term core を独立に実行する（`.github/workflows/mathlib.yml:40-164`）。

#### 12.3 PGO build

`scripts/pgo.sh` は `nl-fast` 専用の 2 段階 build（`scripts/pgo.sh:1-37`）。

1. release asset `pgo-data-1/init.ndjson.gz` を固定 SHA-256 で download・検証・展開。
2. `RUSTFLAGS="-C target-cpu=native -C llvm-args=-align-all-functions=6 -Cprofile-generate=..." cargo build --release --locked --bin nl-fast`。
3. Init を `nl-fast -q -j4` で検査して profile 取得。空白区切り `NL_PGO_TRAIN` で追加 export を混ぜられる。
4. sysroot の `llvm-profdata`（なければ PATH の同名）で merge。
5. 同じ native/align flags に `-Cprofile-use=merged.profdata` を付けて再 build。

cache source hash には `CARGO_ENCODED_RUSTFLAGS` も入るため、PGO の profile-generate/use や target-cpu 変更で別 cache tag になる。

### 13. 再実装時に保持すべき不変条件

1. **全 shard 一致なしに並列 reference を成功にしない。** 入力 digest・全 count・partition 数・assigned 分布の全てを検査する。
2. **fast の worker は依存待ちしない。** ただし全件実行では全宣言の verdict を OR 集約し、選択検査の意味を全体検証と混同しない。
3. **inductive block はどこでも atomic unit。** import の flatten境界、reorder unit、filterした場合の block start、cache unit が一致する。
4. **reference の非担当宣言は「型検査 skip」であって「環境から省略」ではない。** 後続依存のため duplicate を検査した上で登録する。誤って unchecked declaration の型を trust したまま非対応 shard の失敗を見逃さないよう、合流条件と一体で扱う。
5. **persistent session は成功・単調 index・同じ arena epoch に限る。** 任意失敗・項 core・閾値超過で reset し、negative result のうち budget failure を再利用しない。
6. **arena 枯渇の retry を区別する。** warm table starvation の主 core retry、`--fallback` の残余 step による項 core retry、semantic reject の即確定は別物。
7. **reorder 失敗は検査失敗ではない。** 記録なし・sparse/out-of-order・未解決名前では元順のまま進み、`deps` 消費型である点まで再現する。
8. **cache は declaration 単体 hash ではない。** 依存閉包・primitive environment・core・package/source/compiler設定を含める。filter/limit指定時と中断時は旧 key を保持し、無 filter・limit なしの全体完了時は失敗があっても今回受理できた key 集合で自身 section を置き換える。
9. **syntax scanner の fast path は常に general parser と同じ意味へ落とせる。** 未知 layout を reject せず serde 側へ回し、sparse ID を過剰アロケーションに使わせない。
10. **出力 channel と status を保つ。** `nl-ref` は stdout JSON を progress stderr から分離し、`nl-fast` の宣言失敗 stdout・集計 stderr・初期化エラー exit 2・停止 130 を区別する。

## nano-lean の mutation testing と watch/rebuild の実装詳細

この文書は `reference/nano-lean` の現行ソースから、`nl-mutate` / `mutate` と `nl-watch` を再実装できる粒度で抽出したものである。主な一次情報は次のファイル。

- `src/mutate/mod.rs`: 編集モデル、乱数、差分判定、縮小
- `src/mutate/operators.rs`: 16 種類の変異演算子
- `src/mutate/table.rs`: NDJSON 上の参照列挙と dead definition の除去
- `src/bin/nl-mutate.rs`: 実行ループ、外部 oracle、制限時間、成果物
- `src/verdict.rs`: reference / term / value の 3 系統の判定
- `src/bin/nl-watch.rs`: rebuild、イベント処理、子プロセス管理、増分 reload
- `src/fast.rs`, `src/cache/mod.rs`, `src/cache/key.rs`: watch が使う checker と受理キャッシュ
- `tests/mutate.rs`, `.github/workflows/ci.yml`, `.github/workflows/mutate.yml`: 不変条件のテストと継続的な differential test

### 1. mutation の基本モデル

#### 1.1 入力、行番号、編集の表現

NDJSON は空行を取り除き、残りを 1 行 1 `serde_json::Value` として読む。出力時は各 Value をコンパクト JSON として直列化し、必ず改行を付ける。したがって、エラー場所として表示する `line N` は**空行を除いた Value 配列上の 1 始まりの番号**であり、空白行を含む元ファイルの物理行番号とは限らない（`src/mutate/mod.rs:90-104`）。

単一変異は次の 5 種類だけで表現される（`src/mutate/mod.rs:20-88`）。

| Edit | 適用処理 | pin |
|---|---|---|
| `Set(i, ptr, value)` | `lines[i]` の既存 JSON Pointer `ptr` を `value` で置換 | `i` |
| `Replace(i, value)` | 行全体を置換 | `i` |
| `Remove(i)` | 行を削除 | `i` |
| `Duplicate(i)` | 同じ行を `i + 1` に挿入 | `i` |
| `Swap(a, b)` | 2 行を交換 | `a`, `b` |

適用前に元の `Vec<Value>` を複製する。`Set` の Pointer は必ず既存でなければ panic する設計で、変異生成側が有効な場所だけを選ぶ前提である。`pin` は「縮小中に残すべき、編集対象だった元の行」の位置である。縮小後は `Mutant::at(new_pins)` で index だけを張り替え、Pointer・置換値・演算子・期待判定はそのまま再利用する。

参照定義行の判定には、トップレベル key `in`（Name）、`il`（Level）、`ie`（Expr）をこの順に調べる。これらを定義しない行のうち `meta` を持たないものを declaration とみなす（`src/schema.rs:7-25`, `src/mutate/table.rs:6-14`）。以後、「式行」「Name 行」「Level 行」はそれぞれ `ie` / `in` / `il` を持つ定義行を指す。

#### 1.2 期待値 `Expect` の意味

演算子ごとに次の 3 値を付ける（`src/mutate/mod.rs:13-17,141-158`）。

- `Reject`: 変異後の 3 checker が整合し、かつ誰も Accepted にならないこと。全員が `R` でなければならないわけではなく、`R/U` の混在は許す。
- `Agree`: 3 checker が整合することだけを要求する。受理・拒否のどちらでもよく、baseline と signature が変わってもよい。
- `Same`: 整合し、かつ verdict signature が baseline と完全に同じこと。拒否理由などの文字列までは比較しない。

`Same` は性能・表現だけを変える変異に使われ、さらに CLI 側では実行時間の検査も受ける。

### 2. 変異演算子の完全一覧

CLI 名は clap の kebab-case。候補生成は `src/mutate/operators.rs:180-361` の 1 関数で、元の export を変更せず、全候補を列順に生成してから後段で抽選する。この表の「何個生成するか」は条件を満たす各場所ごとなので、1 行から複数の mutant が生まり得る。

| CLI 名 (実装箇所) | 対象と正確な編集 | 期待 |
|---|---|---|
| `loose-bvar` (`operators.rs:209-211`) | `bvar` を持つ各式行について、`/bvar` を整数 **60000** にする。 | `Reject` |
| `dangling-ref` (`:212-220`) | `refs(line)` が列挙した各参照を dangling にする。参照種別がその行自身の定義種別と同じなら自分の ID、違うならその種別の全定義 ID の最大値 + 1 にする。定義が一つもない種別の最大値は 0 とする。 | `Reject` |
| `duplicate-decl` (`:221`) | 各 declaration を直後に複製する。Name/Level/Expr 行と `meta` は対象外。 | `Reject` |
| `drop-decl` (`:222`) | 各 declaration を 1 個削除する。参照が壊れてもよく、削除によって後続だけが不正になる場合も候補にする。 | `Agree` |
| `inductive-count` (`:223-244`) | `inductive` 行を再帰走査し、key が `numParams`, `numIndices`, `numNested`, `numFields`, `numMotives`, `numMinors`, `nfields`, `cidx` の各数値 `n` に対して `n+1` を生成し、さらに `n>0` なら `n-1` も生成する。入れ子の types / ctors / recs なども区別せず走査する。 | `Reject` |
| `inductive-flag` (`:223-244`) | `inductive` 行を再帰走査し、`k`, `isRec`, `isReflexive` の各 bool を反転する。 | `Reject` |
| `unsafe` (`:245-251`) | declaration を再帰走査し、`isUnsafe: false` なら `true` にする候補を作り、任意の `safety` 値に対して `"unsafe"` を書き込む候補も作る。`safety` がすでに `"unsafe"` でも除外しない。 | `Reject` |
| `reorder` (`:252-263`) | `inductive` 行内で、key が `rules` または `ctors`、長さ 2 以上、かつ JSON Pointer が `/inductive/ctors` で始まらない配列を選び、先頭 2 要素を交換する。つまり `/inductive/ctors` 自身とその下の配列は明示的に除外する。 | `Reject` |
| `swap-decls` (`:264-268`) | 各 declaration を、**物理的に次の行ではなく後続の最初の declaration** と交換する。その間の Name/Level/Expr 行も一緒に位置関係が変わる。最後の declaration には候補がない。 | `Agree` |
| `retarget-expr` (`:269-285`) | 各 Expr 参照について、後述の same-type class に属する別 ID `new` に張り替える。自身が Expr 定義行なら `new < その行の式ID` を必須とし、definition でない declaration 行では ID 上限を設けない。 | `Agree` |
| `unfold` (`:286-301`) | Const 式を、対応する definition/theorem の本体式コピーで行ごと置き換える。コピーには元の Const 行と同じ `ie` を復帰させる。選べる本体・前方参照制約は後述。 | `Same` |
| `level-op` (`:302-323`) | `max` を `imax` に、`imax` を `max` に置き換える。置換後の行は `{il: 元のil, 新演算子: 元の引数}` だけ。さらに `param` を持つ行を `{il: 元のil, succ: 0}` に置き換える。 | `Agree` |
| `nat-literal` (`:324-333`) | 10 進文字列の `natVal` を任意精度整数として読み、その値 + 1 を再び 10 進文字列として書き込む。固定幅整数の overflow はない。 | `Agree` |
| `hints` (`:334-341`) | `def` 行の `/def/hints` を `"abbrev"`, `"opaque"`, `{"regular":1}` のうち現在値と異なる各値にする。最大 3 候補。 | `Same` |
| `thm-to-def` (`:342-347`) | `thm` の body をコピーし、`hints = "opaque"`, `safety = "safe"` を追加・上書きして、行全体を `{def: body}` にする。name/type/value などの他フィールドは保持する。 | `Same` |
| `quot-axiom` (`:348-359`) | `quot` 行から `name`, `levelParams`, `type` を取り、`isUnsafe:false` を付けた `{axiom:{...}}` に行全体を置き換える。 | `Reject` |

#### 2.1 `dangling-ref` のための参照列挙

`refs` は general-purpose の JSON 再帰走査ではなく、export schema に沿った網羅的な列挙である（`src/mutate/table.rs:16-91`）。引数が配列なら各要素の Pointer `/.../i` を個別の参照とし、数値ならその Pointer を 1 個追加する。存在しない、または別型のフィールドは黙って飛ばす。

- Name 定義: `/str/pre`, `/num/pre` は Name。
- Level 定義: `/succ`, `/max`, `/imax` は Level、`/param` は Name。
- Expr 定義: `/sort` は Level、`/const/name` は Name、`/const/us` は Level 配列、`/app/fn`, `/app/arg` は Expr。`lam`, `forallE`, `letE` では `/.../name` が Name、`type`, `value`, `body` が Expr。さらに `/proj/typeName` (Name), `/proj/struct` (Expr), `/mdata/expr` (Expr)。
- declaration 共通: `name`, `levelParams`, `all`, `ctors`, `induct` は Name、`type`, `value` は Expr。各 `rules[i]` では `ctor` (Name), `rhs` (Expr)。`inductive` は `types`, `ctors`, `recs` の各要素にこの処理を適用する。それ以外の declaration は宣言種別を前置きにした body に適用し、`meta` は除外する。

同種参照を自分の ID に向けるのは、常に `max+1` にするより確実に壊すための分岐である。再実装時にこの違いを省くと、自己循環を検査する経路を fuzz できない。

#### 2.2 `retarget-expr` の same-type class

候補を事前計算する処理は `src/mutate/operators.rs:73-134`。型ではなく単なる ID 一致で交換しないのが要点である。

1. 全 Expr 定義を `id -> line` に写像する。
2. 型 `ty` を調べ、`forallE` なら `body` の Expr ID をたどり続け、`sort` に到達したら「type former」とする。type former に対応する名前は交換対象の宣言表から除外する。
3. 全 declaration について、`name` と `type` がある type former でない項目を `{name -> (type ID, levelParams の JSON 表現)}` に登録する。inductive では `types`, `ctors`, `recs` の各要素、それ以外では宣言本体を調べる。
4. 全 Expr 定義のうち：
   - `const` は、宣言表に名前がある場合だけ、`type ID + 宣言の levelParams + const.us の JSON` を class key とする。
   - `natVal` は共通 key `natVal`、`strVal` は共通 key `strVal`。
   - 他の式種別は class を持たない。
5. class の要素数が 2 以上のものだけを残し、各 ID から class 全 ID への map とする。
6. 参照先 old ID について、この map の別 ID に交換する。Expr 定義行では new が自分の定義 ID より小さい場合だけなので、式定義の参照順を維持できる。

これにより「同じ型・同じ宇宙パラメータ構成の閉じた Const」「Nat literal 同士」「String literal 同士」を交換する。交換後の declaration の意味は変わり得るため、期待は `Same` ではなく `Agree` である。

#### 2.3 `unfold` の対象選定

本体表 `name -> value Expr ID` の構築は `src/mutate/operators.rs:147-178`。

対象は次をすべて満たす declaration。

- `def` なら `safety == "safe"` かつ `hints != "opaque"`。
- `thm` は本体を持つものとして明示的に許可する。
- `levelParams` が存在する空配列である。宇宙多相な本体を instantiation なしで埋め込まない。
- 名前の先頭 namespace が `Nat` でも `String` でもない。これらは kernel が名前で加速するため、無理に展開して literal folding と加速経路の差を混ぜない。

先頭 namespace は Name 定義を順にたどって求める。`str` の接頭辞または `num.i` をその段の文字列とし、親の root が空でなければそれを継承し、そうでなければその段の文字列を root とする。

`const` 式を本体で置き換える直前には、コピーした本体の全 Expr 参照が `参照先ID < 現在のconst行のID` かを検査する。Name/Level 参照はこの条件では検査しない。1 個でも前方・自己の Expr 参照があれば候補を出さない。これで新たな dangling forward reference を作らず、意味不変の表現変更に絞る。

### 3. differential test の判定手続き

#### 3.1 3 checker と signature

`mutate::check` は render した NDJSON を `verdict::check` に渡す（`src/mutate/mod.rs:200-202`）。返る順序は常に次の 3 つ（`src/verdict.rs:61-89,92-162`）。

1. `reference`: `check_export` による reference kernel。
2. `fast`: `Core::Term`。
3. `value`: `Core::Value`。

Term と Value では宣言を先頭から順に検査し、Accepted でない最初の宣言で止まるため、その verdict がファイル全体の verdict になる。今回の differential 用 `fast` は `persist=false` で、各宣言後に Value session を reset する。一方、reference は export checker を直接呼ぶ。

各 verdict は次の 1 文字に投影する。

- Accepted = `A`
- Rejected = `R`
- Unsupported = `U`
- Internal = `I`

例えば `AAA` は全受理、`RRR` は全拒否。`agree` の定義は非常に重要で、「Internal が一つもない」かつ「Accepted と Rejected が混在していない」ことである。Unsupported はこの不一致判定に直接参加せず、`A/U/U` や `R/U/U` は agree になり得る。

判定は優先度順に次のとおり（`src/mutate/mod.rs:128-168`）。

```text
finding(expect, baseline, v):
    if not v.agree():
        if いずれかが I: return "internal error"
        else:            return "checkers disagree"

    if expect == Reject and いずれかが A:
        return "accepted an invalid export"
    if expect == Same and signature(v) != signature(baseline):
        return "verdict changed"
    return None
```

補助検査 `declined(v)` は「1 つ以上が A かつ 1 つ以上が U」のとき真。agree がこの組み合わせを許すため、誤受理を隠す可能性を別途報告する。ただし finding がある場合は declined 数に入れず、finding がない通常経路だけで表示・計数する。declined は finding ではなく、単独では exit code を失敗にしない（`src/bin/nl-mutate.rs:168-181,213-216`）。

#### 3.2 baseline と実行ループ

CLI の主処理は `src/bin/nl-mutate.rs:124-216`。

1. 入力を読み、全候補と同じ `Limits::default()` で baseline を 3 checker にかける。
2. baseline の経過時間を `T` とし、common budget を `B = 10*T + 1秒` とする。
3. `!baseline.agree()` なら表示して終了失敗。ただし、**baseline に `AAA` を明示的には要求しない**。A/U だけ、R/U だけなどでも agree なら進む。通常は valid export を与える前提である。
4. 指定があれば外部 oracle を初期化する。oracle の timeout は **`10*B`**。
5. `--op` がなければ enum 宣言順の全 16 演算子、指定されれば 1 個を処理する。
6. 演算子ごとに全 candidate を生成してから、後述の RNG で `per-op` 個以下まで削除する。
7. 各 mutant を元の baseline lines に一回だけ適用して 3 checker を動かす。mutant を次々に累積適用はしない。
8. `(operator, signature)` を tally に計上してから、internal finding → oracle disagreement → performance timeout の順で finding を決める。
9. finding でも、そこで止まらずに全 candidate を続ける。`--out` があれば各 finding を縮小して保存する。
10. 最後に演算子・signature ごとの件数、`tried / findings / declined` を出力し、findings > 0 のときだけ exit code 1。

通常の file I/O や parse 失敗、baseline disagreement も失敗終了である。summary は A/R/U/I の signature を数えるもので、詳細な拒否理由の同一性を示すものではない。

#### 3.3 performance-only edit の時間判定

`Expect::Same` の mutant だけ、3 checker の実行時間 `e` が `B > 10*T+1秒` なら `performance edit exceeded time budget` とする（`src/bin/nl-mutate.rs:163-176`）。外部 oracle の実行時間はこの `e` に含まれない。`Reject` / `Agree` には時間制限を適用しない。

finding の優先順位は次で固定である。

```text
mutate::finding(...)
    → "the oracle disagrees"
    → "performance edit exceeded time budget"
```

したがって内部でも差分があるなら内部側の理由が保存され、時間超過だけの場合に performance finding となる。

### 4. 外部プログラムを oracle にする方法

実装は `src/bin/nl-mutate.rs:39-117`。

#### 4.1 プロセス API

`--oracle PROGRAM` は shell 経由ではなく、次の形式で直接起動する。

```text
PROGRAM TEMP_DIR/nl-mutate-PID.ndjson
```

起動前に検査対象の全 NDJSON をその一時ファイルへ上書きする。stdout/stderr は null、stdin は特別に設定しない。終了 status の解釈は次だけ。

| 外部 kernel の結果 | `Oracle::run` |
|---|---|
| exit code 0 | `Some(true)` = accept |
| exit code 1 | `Some(false)` = reject |
| それ以外の code、signal、spawn/write/wait エラー | `None` |
| timeout | child を kill して wait し、`None` |

5ms ごとに `try_wait` する polling である。`None` は oracle disagreement として数えず、その mutant について無視する。timeout は baseline の 3 checker 時間から作った `10*B` で、内部の Same edit 用 `B` より一段長い。

初期化時に baseline を外部 kernel に与え、`Some(true)` の場合だけ以後の比較を有効にする。baseline を受理しない・timeout・起動失敗なら一度だけ `the oracle does not accept the baseline, so it is not consulted` と表示し、その後は oracle なしで実行する。これは fatal ではない。一時ファイルは各呼び出しで再利用し、正常な有効化後の最後に削除する。oracle を初回から無効化した場合や途中で早期 return した場合の後始末は通常終了パスと同じではない。

#### 4.2 oracle disagreement の正確な論理

内部 3 checker の finding がない場合だけ、外部 kernel を mutant にも走らせる。`policy` 対象は `unsafe`, `inductive-count`, `inductive-flag` の 3 演算子。

```text
oracle result = accept:
    policy でなく、内部のいずれかが R なら disagreement
    それ以外は無視
oracle result = reject:
    内部のいずれかが A なら disagreement
    それ以外は無視
oracle result = None:
    無視
```

Lean は unsafe definition を受理し、inductive metadata を再計算するため、Lean 側が accept したからといって、この 3 演算子に対する nano-lean の policy 拒否を不一致とみなさない。逆にこれらを Lean が reject したのに nano-lean の誰かが accept した場合は、通常どおり不一致である（`Oracle::disagrees`, `nl-mutate.rs:75-87`）。oracle は内部 checker の U/A の論理を単純置換しないこと、外部 kernel を常に走らせるのではなく internal finding を優先することが再現のポイントである。

### 5. 乱数・候補抽選・再現性

RNG は SplitMix64 型の非常に小さな独自実装（`src/mutate/mod.rs:106-126`）。

```text
G = 0x9e3779b97f4a7c15
new(seed):       state = seed XOR G
next_u64():
    state = wrapping_add(state, G)
    z = state
    z = (z XOR (z >> 30)) * 0xbf58476d1ce4e5b9   # wrapping
    z = (z XOR (z >> 27)) * 0x94d049bb133111eb   # wrapping
    return z XOR (z >> 31)
below(n):        next_u64() % n
```

抽選は shuffle ではなく、以下の swap-remove である（`src/bin/nl-mutate.rs:155-158`）。

```text
while candidates.len > per_op:
    k = rng.below(candidates.len)
    candidates.swap_remove(k)   # 末尾を k に移し、末尾を削除
```

- 重複のない部分集合になる。
- candidate の順序は残存順ではなくなる。finding の表示順と `--out` の連番にもこの順序が反映される。
- 演算子ごとに seed を reset せず、1 個の RNG を全演算子にわたって共有する。
- 必要な乱数消費数は各演算子の `max(0, 全候補数 - per_op)`。後の演算子の subset を再現するには前の演算子の候補数と削除回数も一致させる必要がある。
- `per-op = 0` でも同じループですべて削除できる。空 vector に対して `below(0)` を呼ぶことはない。

seed のデフォルトは 0、`per-op` は 50。source・入力・演算子集合・`per-op` が同じなら候補抽選は再現できる。ただし finding 全体の再現には checker の実装と limits も必要であり、performance finding は machine load、外部 oracle の結果はその program/toolchain に依存する。

tests の `seeded_sweep_finds_nothing` も上と同じ swap-remove を使うが、seed 1 の RNG を fixture 3 個にわたって共有し、各演算子 8 個だけを試す（`tests/mutate.rs:17-36`）。ここでも単一演算子を先頭から 8 個試すのとは別の経路になる。

### 6. shrink / compact の完全な手続き

#### 6.1 2 段階の縮小対象

縮小はフィールド値を小さくするのではなく、次の 2 操作だけを行う（`src/mutate/mod.rs:171-198`）。

1. declaration を後ろから 1 個ずつ削除する。
2. declaration 群または pin から到達しない Name/Level/Expr 定義と、重複定義を `compact` で取り除く。

変異対象の元行は pin として必ず残す。ID を採番し直さず、参照も書き換えず、行だけを間引くため、`Mutant::at` の Pointer と置換内容をそのまま再適用できる。

#### 6.2 `compact` の到達可能性アルゴリズム

実装は `src/mutate/table.rs:94-131`。

```text
live = empty set of (Ref kind, ID)

# 逆方向: 必要な定義を決める
for i from last to first:
    if lines[i] が定義行:
        keep = pins.contains(i) OR live.contains(defines(lines[i]))
    else:
        keep = true       # declaration と meta はここでは全て残す
    if keep:
        for ref in refs(lines[i]):
            live.add(ref.kind, ref.target_ID)

seen = empty set
out = []
for i from first to last:
    pinned = pins.contains(i)
    if lines[i] が定義行 and not pinned:
        d = defines(lines[i])
        if d not in live OR d already in seen:
            continue
        seen.add(d)
    at[i] = out.len
    out.push(lines[i])

new_pins[j] = at[pins[j]]
return out, new_pins
```

逆方向走査は、export が後方の declaration から前方の定義を参照する順序を利用している。pin された定義行は live 判定と重複除去を免れる。定義でない行は原則残るので、declaration の削減は別フェーズが担当する。第二走査で初めて現れた live 定義だけを残すため、同じ `(kind,id)` の重複も除く。

#### 6.3 greedy shrink

```text
loop:
    before = lines.len

    for i = lines.len-1 downTo 0:
        if lines[i] が declaration and i not in pins:
            candidate = lines without i
            moved[p] = pins[p] - (pins[p] > i ? 1 : 0)
            if keep(candidate, moved):
                lines, pins = candidate, moved

    compacted, moved = compact(lines, pins)
    if compacted.len < lines.len and keep(compacted, moved):
        lines, pins = compacted, moved

    if lines.len == before:
        return lines, pins
```

高価だが単純で、各試行は candidate 全体を clone する。後ろから消すので、受理した削除による index 移動は未処理の小さい index に影響しない。1 周で減った限りもう一周する。`compact` は「短い」場合にだけ試し、単独で finding を失うなら採用しない。これは局所的・決定論的な greedy fixpoint であり、行数の大域最小を保証しない。

#### 6.4 CLI が要求する不変条件

finding ごとの `keep(candidate, moved_pins)` は、単に reject するだけではなく次をすべて満たす（`src/bin/nl-mutate.rs:183-198`）。

1. **縮小後の基底候補 `c` の内部 verdict signature が、元 baseline と同じ。**
2. oracle が有効なら `c` を外部 kernel が必ず受理する。
3. `small = original_mutant.at(moved_pins).apply(c)` として、同じ単一編集を再適用できる。
4. `small` の内部 signature が、縮小開始時の finding の signature `wanted` と完全に同じ。
5. 同じ `judge` が、**同じ理由文字列 `why`** を返す。`checkers disagree` と `internal error`、`accepted an invalid export` などを縮小途中で入れ替えない。

つまり保存対象は「最小化した export」ではなく、常に「最小化基底 `base` に同じ変異を再適用した `small`」である。ファイル名は `{入力file_stem}-{operator}-{全体finding連番}.ndjson`、指摘後の `shrunk to N lines` の N はこの small の行数。

重要な例外として、`why` が performance timeout だけの場合、shrink の `keep` は `judge(...) == Some(why)` を要求するが、`judge` 自身には performance timeout 判定がない。このままでは performance-only finding を小さくする predicate を満たせず、通常は縮小が進まない。再現実装で「全 finding が必ず縮む」と仮定してはいけない。

テストが固定している代表的不変条件は次のとおり（`tests/mutate.rs:38-102`）。

- 複数 fixture で `compact(lines, [])` の詳細 verdict 表示が元と一致する。
- 最後の declaration の `duplicate-decl` は `RRR` を作る。
- 縮小しても基底は `AAA`、最後の名前は失われず、変異再適用後も `RRR`。
- pin の再配置後に元の編集を再適用して witness が得られる。

### 7. differential campaign と外部 Lean 連携

#### 7.1 通常 CI

`.github/workflows/ci.yml:23-46` は release mode で `verdicts`, `mutate`, `cli` test を実行し、`derivecheck` feature でも差分 test を行う。mutation sweep は全 `tests/fixtures/*.ndjson` に対して seed 1、各演算子 200 個、`--out mutants` で実行する。

`forged-nat-add.ndjson` だけは除外する。この fixture は意図的に forged `Nat.add` を含み、literal folding と unfolding の不一致を設計上持つため、通常の「finding ゼロ」キャンペーンには混ぜない。

#### 7.2 公式 Lean kernel を使う CI

同 workflow の `oracle` job (`ci.yml:48-88`) は `leanprover/lean-kernel-arena` の固定 revision を取得し、`checkers/official` を Lean `v4.34.1` で build する。生成物 `.lake/build/bin/kernel` を `--oracle` に渡し、同じ fixtures を seed 2 / 各演算子 200 個で試す。失敗時には縮小 mutant を artifact として保存する。

#### 7.3 週次の外部 export

`.github/workflows/mutate.yml` は週 1 回（月曜 03:17 UTC）に seed を `GITHUB_RUN_NUMBER*3+k+100`（k=0,1,2）で変えて全 fixtures を検査する。さらに `NestedShapes.lean` を Lean `v4.34.1` で `.olean` に build し、外部 executable `olean-export` **0.5.0** で指定した nested/mutual inductive 群だけを `nested-shapes.ndjson` に export して同じ sweep に加える（`mutate.yml:29-54`）。

ここで忠実に再現すべきなのは「手元の小さな JSON だけを乱改する」ことではなく、次の 3 層を組み合わせていることである。

1. 独立した reference / term / value 間の differential。
2. 必要に応じた公式 Lean kernel との differential。
3. 毎回同じ fixture だけでなく、外部 Lean + exporter が生成する複雑な nested inductive export と、回転する seed。

### 8. `nl-watch`: 再ビルドから増分検査まで

CLI 概要よりも、ここでは watch 独自の制御に絞る。実装は `src/bin/nl-watch.rs`、共通 checker は `src/fast.rs`。

#### 8.1 起動時に一度だけ行う処理

`main` (`nl-watch.rs:311-355`) の初期化順は次のとおり。

1. `nano-lean.toml` を読む。`-j`、config の `threads`、利用可能 parallelism、最後に 1 の順でスレッド数を決める。
2. `config.checks(threads, trace=false, quiet=true)` を作る。デフォルトでは Value core、native-only、`session_mib=64` など config 由来の設定を使う。
3. SIGINT / SIGTERM に、atomic bool `QUIT` を立てる handler を設定する。
4. `lake env printenv` を一度だけ実行し、stdout から `LEAN_PATH` と `LEAN_SYSROOT` を取る。`LEAN_PATH` を path list として展開し、末尾に `LEAN_SYSROOT/lib/lean` を加える。各 `lake` 呼び出しが秒単位で高いため、build のたびには再取得しない。この呼び出しの exit status 自体は検査していない（`nl-watch.rs:294-309`）。
5. current directory `.` を notify の recursive watcher に登録し、即座に最初の build/check cycle を実行する。

つまり watcher が保持するのは `Cli`, `Config`, `Checks`、search path、そして `Option<olean_export::Env>` である。`Env` だけを cycle 間で温存する。

#### 8.2 どの変更を拾うか

`relevant` (`nl-watch.rs:52-60`) は path 内の通常 Component のいずれかが UTF-8 文字列として `.` で始まるなら隠し path とみなして除外する。残りのうち次だけを受け付ける。

- extension が `lean`
- ファイル名が `lakefile.toml`
- ファイル名が `lake-manifest.json`

これにより `.lake` 等の変更は trigger しない。event 内の path が一つでも relevant なら、event その他の情報を捨てて `()` を channel に送る。通知エラーと non-relevant event は無視する。

50ms POLL、debounce 100ms、子プロセスへの grace 3 秒、出力 tail 各 stream 64KiB が固定値である（`nl-watch.rs:17-21`）。

#### 8.3 build cycle の擬似コード

`Watch::cycle` (`nl-watch.rs:217-244`) は以下。

```text
clear screen; print "building..."
build = --build CMD があれば CMD
        なければ "lake build " + modules.join(" ")
status, combined_output = run_in_new_process_group("sh", ["-c", build])
                              unless interrupted
if interrupted:
    return Interrupted
if status is not success:
    clear screen; print combined_output and failure time
    return Failed

clear screen; print "checking..."
cycle = check_loaded_environment(...)
print pass/fail total time (Interrupted 以外)
return cycle
```

`--build` は完全な shell command である。modules は custom command に自動追記されない。default command の module 名は shell 用に quote せず join するため、再実装でもここを内部 argv 起動に変更すると CLI の意味が変わる。build 成功時の出力は表示せず捨て、失敗時だけ保存済み tail を表示する。build 失敗では `Env::reload` も checker も行わない。

#### 8.4 子プロセス群の停止と出力

`Job` (`nl-watch.rs:112-176`) は Unix の `process_group(0)` で子を新しい process group の leader にする。stdin は null、stdout/stderr は別 pipe にし、それぞれ reader thread で drain する。

終了待ち中は `try_wait` と change channel の 50ms poll を組み合わせ、変更または QUIT があれば実行を中止する。中止は：

1. `kill(-child_pid, SIGTERM)` で process group 全体に送る。
2. 50ms ごとに最大 3 秒待つ。
3. `kill(-child_pid, SIGKILL)` を送り、child を wait する。

直接の shell だけを殺さず、build が spawn した孫も同じ group で止めるのが要点である。interrupted job の出力は使わない。

各 stdout/stderr について独立して最後の 64KiB だけを保持する。溢れた byte 数を `[N earlier bytes dropped]`、read error を `[read failed: ...]` として結果に付ける。最終表示は時系列に merge せず **stdout tail → stderr tail** の順に連結する。reader panic も診断文字列化する（`tail` / `output`, `nl-watch.rs:79-109,166-176`）。

#### 8.5 デバウンスと restart 条件

主 loop は次の状態遷移である（`settle`, `main`, `nl-watch.rs:187-199,345-354`）。

```text
while not QUIT:
    result = cycle()
    if result == Passed or Failed:
        次の relevant event を待つ
        event が来たら「100ms の無イベント期間」ができるまで受信し続ける
    if result == Interrupted:
        すでに変更済みなので、新たな第一イベントは待たず
        「100ms の無イベント期間」まで queue を掃除して即 rebuild
```

実行中の変更検知は 50ms ごと。変更を読み取った build/check は stop され、settle 後に build からやり直す。完了済み cycle の後は変更が来るまで待つので、polling rebuild ではない。

watcher channel の切断処理には意図的な違いがある。`changed()` は disconnect 後も 50ms sleep して false を返し、busy loop を避ける。一方、完了後の `settle()` が最初の event 待ちで disconnect を見ると `nl-watch: watcher stopped` で異常終了する（`nl-watch.rs:63-71,187-199`）。

#### 8.6 `Env` の reload と checker の再構成

`Watch::check` (`nl-watch.rs:246-291`) は cycle ごとに次を行う。

1. 初回だけ `Env::open(search_path, root_modules, checking_threads)`。2 回目以降は既存 `Env::reload()` を使う。変更 module だけの reload は `olean_export::Env` に委譲し、watch 自身で module 選択を実装しない。
2. 新しい `Arena` を作り、`import::from_env` で現在の Env から `Store` を構築する。Arena / Store / checker session は使い回さない。
3. import buffer のメモリを解放する `release_import_memory` を呼ぶ。
4. `Config::admit` で trusted prelude と許可 axiom の条件を確認する（`src/fast.rs:93-104`）。
5. content cache を開き、全 declaration index `0..declars.len` を対象に checker を spawn する。
6. checker 実行中に変更か QUIT があれば shared stop flag を立てる。worker は各 declaration job の境界で stop を見る。watch 側は worker の完了を join してから後処理する。
7. cache が有効なら、checker が失敗しても中断しても保存する。保存の `keep` 引数は `stopped`。
8. `stopped` なら exit code より優先して Interrupted、それ以外は code 0 だけ Passed、非 0 は Failed。

reload による Env の温存と、 declaration 受理 cache による検査 skip は別の最適化である。新規ファイル編集後にも Store 自体は再構成されるため、「env を保持する = checking 結果の全メモリを保持する」ではない。

#### 8.7 受理キャッシュの内容と中断時の保存

default path は `.lake/nano-lean.accepted`、`config.cache` があればそれで置き換える（`nl-watch.rs:20,257-274`）。format は olean-export accepted store で、`nano-lean` section を使い他 checker の section は保持する（`src/cache/mod.rs:1-20,39-128`）。

cache section を有効とみなす tag は、次を BLAKE3 で hash したもの。

- 固定 magic `NLCACHE1`
- package version と source hash から作る build 文字列
- Term / Value の core 識別子
- primitives など、名前経由で到達する宣言を含めた environment key

declaration key は単なるソース mtime ではなく content hash で、declaration 本体だけでなく参照 closure を含む。inductive block は block 全体を 1 unit とする。cache から実際に skip できるのは Def / Thm / Opaque で、axiom や inductive 等は `key=None`（`src/cache/key.rs:1-82`）。primitive が undeclared name を参照して environment key を作れないときは cache 全体を None にし、warning 付きで無効化する。

各 worker は cache hit かつ `cache_audit=false` なら検査せず、その key を今回の accepted list に加える。miss または audit なら実際に検査し、受理できた key だけを記録する（`src/fast.rs:200-290,363-385`）。

保存時の `keep` は重要である（`src/cache/mod.rs:105-128`）。

- **完了時 `keep=false`**: 今回実際に処理した、あるいは hit で読んだ accepted keys だけを今の tag の section に書く。完了 run は全 index を処理するので、失敗した declaration の key は入らない。
- **中断時 `keep=true`**: 今回の accepted keys に、ロード時点の同 tag の stored keys も全部加える。まだ訪れていない declaration の過去の受理記録を失わない。
- sort + dedup し、他 checker sections を残して file を置き換える。

`cache_audit=true` の場合、受理記録があっても再検査し、記録済み declaration が Rejected なら専用エラーにする。通常 run の checker は失敗後も全 declaration をできるだけ進める設計で、watch の cycle 失敗時にも有効な受理結果だけを保存できる（`src/fast.rs:274-290,315-416`）。

### 9. 再実装時のチェックリスト

#### mutation

- [ ] 1 mutant = 1 edit で、必ず元 baseline lines に適用する。
- [ ] 16 演算子の対象条件、特に `reorder` の `/inductive/ctors` 除外、`swap-decls` の「次の declaration」、`dangling-ref` の自己 ID 分岐を一致させる。
- [ ] `retarget-expr` は same-type class を構築し、`unfold` は宇宙なし・reducibility・Nat/String namespace・Expr 前方参照を検査する。
- [ ] `Agree` は R/U 混在を許し、`Same` は詳細理由ではなく A/R/U/I signature を baseline と比較する。
- [ ] baseline は agree だけを検査し、外部 oracle は baseline accept 時だけ有効化する。
- [ ] Fixed SplitMix64 + swap-remove を全演算子で連続使用し、subset と順序を再現可能にする。
- [ ] 外部 oracle の 0/1/その他/timeout と、Lean policy 演算子の非対称処理を正確に実装する。
- [ ] shrink で基底の signature、oracle baseline 受理、変異後 signature、finding 理由の 4 つを保ち、pins を更新する。
- [ ] 保存するのは base ではなく base への変異再適用結果にする。

#### watch

- [ ] 初回即 build、その後は relevant event と 100ms quiet debounce で build から再開する。
- [ ] `sh -c`、新 process group、SIGTERM → 3 秒 → SIGKILL、stdout/stderr 各 64KiB tail を再現する。
- [ ] Lake search path と Config は起動時に一度読み、Env だけを保持して成功 build 後に `reload()` する。
- [ ] checker 中断は shared stop + worker join で行い、完了前に process や thread を放置しない。
- [ ] cache key は mtime ではなく content/dependency closure と build/core/environment tag とする。
- [ ] 中断保存だけ旧 accepted keys を併合し、失敗 declaration を受理済みにしない。

この組み合わせにより、mutation 側は「独立 checker 間の論理差」だけでなく「不正入力の誤受理」と「意味不変な置換での性能後退」も継続的に捉え、watch 側は「高速な保存時開発 loop」と「中断しても次回検査可能な受理結果」を両立している。

## ビルド・実行時資源・最適化の再現条件

- Rust toolchain は `1.97.1`、edition 2024。主な依存は `unbound`、`bumpalo`、`hashbrown`、`rustc-hash`、`num-bigint`、`olean-export`、`mimalloc`、`serde` / `serde_json`、`postcard`、`memmap2`、`clap`。release は最適化 3、fat LTO、codegen unit 1、overflow checks 無効、panic abort。`nl-fast` はグローバルアロケータとして mimalloc を指定する。([rust-toolchain.toml](../reference/nano-lean/rust-toolchain.toml#L1)、[Cargo.toml](../reference/nano-lean/Cargo.toml#L1)、[nl-fast.rs](../reference/nano-lean/src/bin/nl-fast.rs#L13))
- スタックは別途予算扱い。Linux では pthread 属性、macOS では pthread API から領域を取得し、下限に最大 1 MiB（領域の半分を超えない）の red zone を確保。再帰地点で x86-64 の `rsp` または AArch64 の `sp` を読んで下限に達したら decline する。深い再帰が必要な処理は明示的な大きいスタックのスレッドに載せる。fast worker の設定は 256 MiB。未対応の OS / architecture に同じコードをそのまま移植できるとは限らない。([resource.rs](../reference/nano-lean/src/resource.rs#L4)、[fast.rs](../reference/nano-lean/src/fast.rs#L23))
- 予算の種類は Work、Arena、Stack、Checking、NestedExpansion、UniverseComparison。資源枯渇は `Decline::Exhausted` であって意味論上の不等・型エラーではない。特に推測的な変換プローブでの失敗を不等結果として永続化しない。([resource.rs](../reference/nano-lean/src/resource.rs#L58)、[tables.rs](../reference/nano-lean/src/value_checker/tables.rs#L142))
- 大きな export の import バッファ解放後には、worker 数によって解放メモリの保持か OS への返却を選び、個々の worker の高水位を全て残さない。高速化の再現には checker 自体だけでなくアロケータと入力処理も含める。([fast.rs](../reference/nano-lean/src/fast.rs#L152))
- `scripts/pgo.sh` は公開 Init export を取得し SHA-256 照合、`-C target-cpu=native` 等を付け profile-generate で release build、`nl-fast -q -j 4` による学習、`llvm-profdata merge`、profile-use で再 build。追加学習セットは `NL_PGO_TRAIN`。PGO は速度のための選択でありカーネル意味論ではない。生成バイナリの CPU 互換性にも注意する。([pgo.sh](../reference/nano-lean/scripts/pgo.sh#L1))
- README の Mathlib 等の秒数・メモリは特定の M5/M4 Max とスレッド数による報告であり、今回の環境で測った結果ではない。ベンチの微小項・実 export・命令数と arena 容量を用いて実測比較する。([README](../reference/nano-lean/README.md#L84)、[BENCH.md](../reference/nano-lean/docs/BENCH.md#L1))
