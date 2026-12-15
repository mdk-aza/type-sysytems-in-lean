import TypeSystemsInLean.FSSwift.Syntax
import Mathlib.Data.Set.Basic
import Mathlib.Data.List.Basic


namespace FSSwift

-- Example用の補助定義
private def xId : Identifier := ⟨1⟩
private def fooTy : Ty := Ty.classTy ⟨1⟩
private def objectClass : ClassId := ⟨0⟩

/-!

Featherweight Swift の型付け意味論
このファイルでは、Featherweight Swift の型付け意味論に関係する定義を段階的に形式化する。
- 型環境と型付け判断
- Definition 3.2：シグネチャ同値
- Definition 3.3：クラス継承
- Definition 3.4：プロトコル適合
- Definition 3.6：適合集合
- Definition 3.8：coercion
- 宣言検索用の補助定義と、各定義を確認するための例

注：論文の定義と Lean 上の定義が同値であることは、各定義を実装しただけでは保証されない。必要に応じて論文の規則との照合や性質の証明を追加する。
-/

/-! ## 型環境（Typing environment） -/

/--
型環境 Γ を表す。

Γ = [(x₁, τ₁), ..., (xₙ, τₙ)]

各変数 xᵢ と、その変数に対応する型 τᵢ の組を
リストとして保持する。
-/
abbrev TypeEnv := List (Identifier × Ty)

/--
型環境 Γ から変数 x の型を検索する。

変数が見つかった場合は some τ を返し、
見つからなかった場合は none を返す。

同じ変数が複数回現れる場合は、先に現れた組を優先する。
-/
def lookupType : TypeEnv → Identifier → Option Ty
  | [], _ => none
  | (y, ty) :: Γ, x =>
      if y = x then
        some ty
      else
        lookupType Γ x

/-! ## 型付け判断（Typing judgment） -/

/--
型付け判断 Γ ⊢ e : τ を表す。

これは、型環境 Γ のもとで式 e が型 τ を持つことを意味する。

現時点で実装している規則は変数規則のみである。
プロパティ参照、キャスト、メソッド呼び出し、初期化式などの規則は、
ここではまだ定義していない。
-/
inductive HasType (Γ : TypeEnv) : Expr → Ty → Prop where
  /--
  変数の型付け規則：

  lookupType Γ x = some τ
  -----------------------
       Γ ⊢ x : τ

  型環境から変数 x の型 τ を検索できるなら、
  x は型 τ を持つ。
  -/
  | var {x : Identifier} {ty : Ty} :
      lookupType Γ x = some ty →
      HasType Γ (.var x) ty

/-! ## Definition 3.2：シグネチャ同値（Signature equivalence） -/

/--
メソッド宣言の型シグネチャを計算する。

メソッドの引数が
  (x₁ : τ₁), ..., (xₙ : τₙ)
戻り値の型が σ の場合、

  τ₁ → ... → τₙ → σ

をシグネチャとして表現する。

引数名ではなく、引数の型と戻り値の型を使って構成する。
-/
def methodType (m : MethodDecl) : Ty :=
  Ty.fn (m.params.map Prod.snd) m.resultTy

/--
メソッド実装どうしのシグネチャ同値。

メソッド名と、引数型および戻り値型から構成した型シグネチャが
一致することを表す。

この定義が論文の Definition 3.2 と一致するかは、
論文中の同値関係の定義と照合して確認する。
-/
def MethodSignatureEquivalent
    (m₁ m₂ : MethodDecl) : Prop :=
  m₁.name = m₂.name ∧
  methodType m₁ = methodType m₂

/--
メソッド要求どうしのシグネチャ同値。

メソッド要求についても、名前と型シグネチャの
両方が一致することを要求する。
-/
def RequirementSignatureEquivalent
    (m₁ m₂ : MethodReq) : Prop :=
  m₁.name = m₂.name ∧
  Ty.fn (m₁.params.map Prod.snd) m₁.resultTy =
    Ty.fn (m₂.params.map Prod.snd) m₂.resultTy

/-! ## Definition 3.3：クラス継承（Class inheritance） -/

/--
直接のサブクラス関係を表す。

DirectSubclass π c d は、プログラム π に
クラス c の宣言が含まれており、そのスーパークラスが d
であることを意味する。
-/
def DirectSubclass
    (π : Program) (c d : ClassId) : Prop :=
  ∃ decl, decl ∈ π.classes ∧
    decl.name = c ∧ decl.superclass = d

/--
クラス継承関係 π ⊢ c ≤ d を表す。

クラス継承関係を帰納的に定義する。
コンストラクタは反射性、推移性、クラス宣言による直接継承に対応する。
-/
inductive ClassLe (π : Program) : ClassId → ClassId → Prop where
  /-- 反射性：π ⊢ c ≤ c -/
  | refl (c : ClassId) :
      ClassLe π c c

  /--
  推移性：
  π ⊢ c ≤ d    π ⊢ d ≤ e
  -----------------------
          π ⊢ c ≤ e
  -/
  | trans {c d e : ClassId} :
      ClassLe π c d →
      ClassLe π d e →
      ClassLe π c e

  /--
  クラス宣言による直接継承：
  π ⊢ class c : d, P { V M }
  --------------------------
          π ⊢ c ≤ d
  -/
  | classDecl {c d : ClassId} :
      DirectSubclass π c d →
      ClassLe π c d

/-! ## Definition 3.4：プロトコル適合（Protocol conformance） -/

/--
直接のプロトコル適合関係。

プロトコル p の宣言で q が継承先として指定されている場合、
p は q に直接適合する。
-/
def DirectProtocolConformance
    (π : Program) (p q : ProtocolId) : Prop :=
  ∃ decl, decl ∈ π.protocols ∧
    decl.name = p ∧
    q ∈ decl.inherits

/--
プロトコル間の適合関係 π ⊢ p ⊑ q。

Definition 3.4 のプロトコルに関する3つの規則：
1. 反射性
2. プロトコル宣言による直接の適合
3. 推移性

プロトコル間の適合関係を帰納的に定義する。
コンストラクタは反射性、プロトコル宣言による直接の適合、推移性に対応する。
-/
inductive ProtocolConforms
    (π : Program) : ProtocolId → ProtocolId → Prop where
  /-- 反射性：π ⊢ p ⊑ p -/
  | refl (p : ProtocolId) :
      ProtocolConforms π p p

  /-- プロトコル宣言による直接の適合 -/
  | decl {p q : ProtocolId} :
      DirectProtocolConformance π p q →
      ProtocolConforms π p q

  /--
  推移性：
  π ⊢ p ⊑ q    π ⊢ q ⊑ r
  -----------------------
          π ⊢ p ⊑ r
  -/
  | trans {p q r : ProtocolId} :
      ProtocolConforms π p q →
      ProtocolConforms π q r →
      ProtocolConforms π p r

/--
クラスからプロトコルへの直接の適合関係。

クラス宣言の `conformsTo` に q が含まれる場合、
またはクラス拡張で q が適合先として指定されている場合に成立する。
-/
def DirectClassConformance
    (π : Program) (c : ClassId) (q : ProtocolId) : Prop :=
  (∃ decl, decl ∈ π.classes ∧
      decl.name = c ∧
      q ∈ decl.conformsTo)
  ∨
  (∃ protocols methods,
      Ext.classExt c protocols methods ∈ π.extensions ∧
      q ∈ protocols)

/--
クラス c がプロトコル q に適合する関係 π ⊢ c ⊑ q を表す。

この定義には、次の規則を用いる。

- `viaSuperclass`：スーパークラスが適合するプロトコルをサブクラスも継承する。
- `direct`：クラス宣言またはクラス拡張で明示された適合を導入する。
- `viaProtocol`：クラスが直接適合するプロトコルが別のプロトコルに適合するとき、
  その上位プロトコルへの適合も導入する。

`viaProtocol` はこのファイルで追加した規則である。
論文の Definition 3.4 に同じ規則が明示されているか、
または他の規則から導出されるかを確認すること。
-/
inductive ClassConforms
    (π : Program) : ClassId → ProtocolId → Prop where
  /--
  スーパークラスを通じた適合：

  π ⊢ c ≤ d    π ⊢ d ⊑ q
  -----------------------
          π ⊢ c ⊑ q
  -/
  | viaSuperclass {c d : ClassId} {q : ProtocolId} :
      ClassLe π c d →
      ClassConforms π d q →
      ClassConforms π c q

  /--
  クラス宣言またはクラス拡張による直接の適合。
  -/
  | direct {c : ClassId} {q : ProtocolId} :
      DirectClassConformance π c q →
      ClassConforms π c q

  /--
  プロトコル継承を通じた適合。

  クラス c が q に直接適合し、
  q が p に適合するなら、c も p に適合する。
  -/
  | viaProtocol {c : ClassId} {p q : ProtocolId} :
      DirectClassConformance π c q →
      ProtocolConforms π q p →
      ClassConforms π c p

/-! ## プログラム内の宣言の検索（Declaration lookup） -/

/-- プロトコル宣言の検索。 -/
def HasProtocolDecl
    (π : Program) (p : ProtocolId) (decl : Prot) : Prop :=
  decl ∈ π.protocols ∧ decl.name = p

/-- クラス宣言の検索。 -/
def HasClassDecl
    (π : Program) (c : ClassId) (decl : ClassDecl) : Prop :=
  decl ∈ π.classes ∧ decl.name = c

/-- プロトコル拡張の検索。 -/
def HasProtocolExtension
    (π : Program) (p : ProtocolId)
    (methods : List MethodDecl) : Prop :=
  Ext.protocolExt p methods ∈ π.extensions

/-- クラス拡張の検索。 -/
def HasClassExtension
    (π : Program) (c : ClassId)
    (protocols : List ProtocolId)
    (methods : List MethodDecl) : Prop :=
  Ext.classExt c protocols methods ∈ π.extensions


/-!
Example 3.5：プロトコル継承（Protocol inheritance）

プロトコル P、Q、R とクラス C、D が次のように宣言されているとする。

  protocol P {}
  protocol Q : P {}
  protocol R {}
  class C : Object, Q {}
  class D : C, R {}

このプログラムから、Q が P に適合すること、および
クラス継承とプロトコル適合を組み合わせて D が P に適合することを導出する。
具体的なプログラムと証明はファイル末尾の Example 3.5 の節に示す。
-/

/-! ## Definition 3.6：適合集合（Conformance set） -/

/--
型 τ がプロトコル p に適合することを表す。

- クラス型では `ClassConforms` を用いる。
- プロトコル合成型では、合成に含まれる少なくとも1つのプロトコル q について
  q が p に適合することを要求する。
- 関数型と `Self` 型については、この定義では適合を認めない。

この定義は本ファイルで採用した表現であり、
論文の Definition 3.6 の定義域・条件との照合が必要である。
-/
def conformsToProtocol
    (π : Program) (τ : Ty) (p : ProtocolId) : Prop :=
  match τ with
  | Ty.classTy c =>
      ClassConforms π c p
  | Ty.protocol ps =>
      ∃ q, q ∈ ps ∧ ProtocolConforms π q p
  | Ty.fn _ _ => False
  | Ty.selfTy => False

/--
`conf(π, τ)` を表すことを意図した集合である。

型 τ がプログラム π において適合すると、
このファイルの `conformsToProtocol` で判定されるプロトコルを集める。

論文の `conf` の定義と一致するかどうかは、
`conformsToProtocol` の定義も含めて確認する。
-/
def conformanceSet
    (π : Program) (τ : Ty) : Set ProtocolId :=
  { p | conformsToProtocol π τ p }

/-!
Example 3.7：適合集合（Conformance set）

Example 3.5 のプログラムについて、クラス D が P、Q、R に適合することを導出できれば、
`conf(π, D) = {P, Q, R}` が期待される。

ただし、現時点ではこの等式自体を Lean の定理として証明していない。
後続の証明で、各プロトコルへの適合と、それ以外のプロトコルが含まれないことの
両方を確認する必要がある。
-/

/-! ## Definition 3.8：Coercion -/

/--
型 τ から型 σ への coercion 関係を表す。
`Coerces π τ σ` は、プログラム π のもとで型 τ から型 σ への
変換・型の包含を認める関係として定義する。

このファイルでは、次の規則を定義している。

- クラス継承に基づく coercion
- クラス型からプロトコル合成型への coercion
- プロトコル合成型間の coercion
- 関数型の反変・共変性
- 推移性

各規則の条件と向きが論文の Definition 3.8 と一致するかは、
別途照合する。
-/
inductive Coerces (π : Program) : Ty → Ty → Prop where

  /--
  クラス継承：

  π ⊢ c ≤ d
  -----------
  π ⊢ c ≤ d

  クラスの継承関係を型の coercion に反映する。
  -/
  | classInheritance {c d : ClassId} :
      ClassLe π c d →
      Coerces π (.classTy c) (.classTy d)

  /--
  クラスからプロトコル合成型への coercion：

  すべての p ∈ P について c が p に適合するなら、
  c を protocol⟨P⟩ として扱える。
  -/
  | classToProtocol {c : ClassId} {ps : List ProtocolId} :
      (∀ p, p ∈ ps → ClassConforms π c p) →
      Coerces π (.classTy c) (.protocol ps)

  /--
  プロトコル合成型どうしの coercion：

  すべての p ∈ P について、Q に含まれる
  ある q への適合関係が成立するなら、
  protocol⟨P⟩ から protocol⟨Q⟩ への coercion を認める。
  -/
  | protocolToProtocol {ps qs : List ProtocolId} :
      (∀ p, p ∈ ps →
        ∃ q, q ∈ qs ∧ ProtocolConforms π p q) →
      Coerces π (.protocol ps) (.protocol qs)

  /--
  関数型の coercion：

  引数型は反変、戻り値型は共変となる。

  σ₁ ≤ τ₁ かつ τ₂ ≤ σ₂ なら、
  τ₁ → τ₂ ≤ σ₁ → σ₂ となる。
  -/
  | function {τs σs : List Ty} {τr σr : Ty} :
      List.Forall₂ (fun σ τ => Coerces π σ τ) σs τs →
      Coerces π τr σr →
      Coerces π (.fn τs τr) (.fn σs σr)

  /--
  推移性：

  π ⊢ τ ≤ σ    π ⊢ σ ≤ ρ
  -----------------------
          π ⊢ τ ≤ ρ
  -/
  | trans {τ σ ρ : Ty} :
      Coerces π τ σ →
      Coerces π σ ρ →
      Coerces π τ ρ

/-!
Example 3.9：Coercion の例

Example 3.5 のプログラムでは、クラス D は C を継承するため、
`ClassLe` を用いて D から C への coercion を導出できる。

また、D が P、Q、R のすべてに適合することを証明できれば、
`classToProtocol` を用いて D から `protocol [P, Q, R]` への coercion を導出できる。

この節では説明のみを記載しており、これらの coercion の証明はまだ追加していない。
-/

/-! ## Definition 3.6 と Definition 3.8 の確認 -/

#check conformsToProtocol
#check conformanceSet
#check Coerces



/-! ## 型付け判断の例 -/

/-- 例の型環境：xId は fooTy 型を持つ。 -/
def exampleEnv : TypeEnv :=
  [(xId, fooTy)]

/--
変数の型付けの例：

  Γ ⊢ x : Foo

型環境から xId の型 fooTy を検索できることを使って証明する。
-/
theorem exampleVarTyping :
    HasType exampleEnv (.var xId) fooTy := by
  apply HasType.var
  simp [exampleEnv, lookupType]

/-! ## 定義の確認（Basic checks） -/

#check HasType
#check exampleVarTyping

#check methodType
#check MethodSignatureEquivalent
#check RequirementSignatureEquivalent

#check DirectSubclass
#check ClassLe

#check DirectProtocolConformance
#check ProtocolConforms
#check DirectClassConformance
#check ClassConforms

#check HasProtocolDecl
#check HasClassDecl
#check HasProtocolExtension
#check HasClassExtension


/-! ## Example 3.5：具体的なプログラムと導出例 -/

/-- Example 3.5 のプロトコル識別子。 -/
def protoP : ProtocolId := ⟨1⟩
def protoQ : ProtocolId := ⟨2⟩
def protoR : ProtocolId := ⟨3⟩

/-- Example 3.5 のクラス識別子。 -/
def classC : ClassId := ⟨1⟩
def classD : ClassId := ⟨2⟩

/-- P、Q、R の宣言。Q は P を継承する。 -/
def exampleProtocols : List Prot :=
  [ { name := protoP
      inherits := []
      requirements := [] },
    { name := protoQ
      inherits := [protoP]
      requirements := [] },
    { name := protoR
      inherits := []
      requirements := [] } ]

/-- C は Object を継承し、Q に適合する。 -/
def exampleClassC : ClassDecl :=
  { name := classC
    superclass := objectClass
    conformsTo := [protoQ]
    properties := []
    methods := [] }

/-- D は C を継承し、R に適合する。 -/
def exampleClassD : ClassDecl :=
  { name := classD
    superclass := classC
    conformsTo := [protoR]
    properties := []
    methods := [] }

/-- Example 3.5 のプログラム全体。 -/
def exampleProgram : Program :=
  { protocols := exampleProtocols
    classes := [exampleClassC, exampleClassD]
    extensions := []
    main := Expr.var xId }

/-! ### 補題1：Q は P に適合する -/

theorem exampleQConformsP :
    ProtocolConforms exampleProgram protoQ protoP := by
  apply ProtocolConforms.decl
  unfold DirectProtocolConformance
  exact ⟨
    { name := protoQ
      inherits := [protoP]
      requirements := [] },
    by simp [exampleProgram, exampleProtocols],
    rfl,
    by simp
  ⟩

/-! ### 補題2：D は C を継承する -/

theorem exampleDSubclassC :
    ClassLe exampleProgram classD classC := by
  apply ClassLe.classDecl
  unfold DirectSubclass
  exact ⟨exampleClassD, by simp [exampleProgram], rfl, rfl⟩

/-! ### 補題3：C は Q に適合する -/

theorem exampleCConformsQ :
    ClassConforms exampleProgram classC protoQ := by
  apply ClassConforms.direct
  unfold DirectClassConformance
  left
  exact ⟨
    exampleClassC,
    by simp [exampleProgram, exampleClassC],
    rfl,
    by simp [exampleClassC, protoQ]
  ⟩

/-! ### 補題4：C は P に適合する -/

theorem exampleCConformsP :
    ClassConforms exampleProgram classC protoP := by
  apply ClassConforms.viaProtocol
  · unfold DirectClassConformance
    left
    refine ⟨exampleClassC, ?_, rfl, ?_⟩
    · simp [exampleProgram, exampleClassC]
    · change protoQ ∈ [protoQ]
      simp
  · exact exampleQConformsP

/-! ### 定理5：D は P に適合する -/

theorem exampleDConformsP :
    ClassConforms exampleProgram classD protoP := by
  exact ClassConforms.viaSuperclass
    exampleDSubclassC
    exampleCConformsP

#check exampleQConformsP
#check exampleDSubclassC
#check exampleCConformsQ
#check exampleCConformsP
#check exampleDConformsP

end FSSwift
