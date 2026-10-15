import TypeSystemsInLean.FSSwift.Syntax

namespace FSSwift

/-!
Featherweight Swift の型付け意味論

このファイルでは、次の内容を定義する。
- 型環境と型付け判断
- Definition 3.2：シグネチャ同値
- Definition 3.3：クラス継承
- プログラム内の宣言の検索
- 基本的な動作確認用の例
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

現段階では、変数に対する型付け規則のみを定義する。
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
  (m.params.map Prod.snd).foldr Ty.fn m.resultTy

/--
メソッド実装どうしのシグネチャ同値。

Definition 3.2 に従い、メソッド名と型シグネチャが
両方とも一致することを要求する。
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
  (m₁.params.map Prod.snd).foldr Ty.fn m₁.resultTy =
    (m₂.params.map Prod.snd).foldr Ty.fn m₂.resultTy

/-! ## Definition 3.3：クラス継承（Class inheritance） -/

/--
直接のサブクラス関係を表す。

DirectSubclass π c d は、プログラム π に
クラス c の宣言が含まれており、そのスーパークラスが d
であることを意味する。

これは、クラス宣言に直接記述された継承関係である。
-/
def DirectSubclass
    (π : Program) (c d : ClassId) : Prop :=
  ∃ decl, decl ∈ π.classes ∧
    decl.name = c ∧
    decl.superclass = d

/--
クラス継承関係 π ⊢ c ≤ d を表す。

Definition 3.3 の3つの推論規則に対応する。

1. 反射性（refl）
   π ⊢ c ≤ c

2. 推移性（trans）
   π ⊢ c ≤ d    π ⊢ d ≤ e
   -----------------------
           π ⊢ c ≤ e

3. クラス宣言（classDecl）
   π ⊢ class c : d, P { V M }
   --------------------------
           π ⊢ c ≤ d

この帰納的定義により、直接の継承関係から
反射性と推移性を満たす継承関係を導出できる。
-/
inductive ClassLe (π : Program) : ClassId → ClassId → Prop where

  /--
  反射性：

  どのクラスも自分自身に対して継承関係を持つ。
  -/
  | refl (c : ClassId) :
      ClassLe π c c

  /--
  推移性：

  c が d を継承し、d が e を継承するなら、
  c は e を継承する。
  -/
  | trans {c d e : ClassId} :
      ClassLe π c d →
      ClassLe π d e →
      ClassLe π c e

  /--
  クラス宣言による直接継承：

  プログラム中のクラス c のスーパークラスが d なら、
  c は d を継承する。
  -/
  | classDecl {c d : ClassId} :
      DirectSubclass π c d →
      ClassLe π c d

/-! ## プログラム内の宣言の検索（Declaration lookup） -/

/--
プロトコル宣言の検索。

プロトコル宣言 decl がプログラム π に含まれ、
その名前が p であることを表す。
-/
def HasProtocolDecl
    (π : Program) (p : ProtocolId) (decl : Prot) : Prop :=
  decl ∈ π.protocols ∧ decl.name = p

/--
クラス宣言の検索。

クラス宣言 decl がプログラム π に含まれ、
その名前が c であることを表す。
-/
def HasClassDecl
    (π : Program) (c : ClassId) (decl : ClassDecl) : Prop :=
  decl ∈ π.classes ∧ decl.name = c

/--
プロトコル拡張の検索。

プロトコル p に対する、指定されたメソッド群を持つ
拡張宣言がプログラム π に含まれることを表す。
-/
def HasProtocolExtension
    (π : Program) (p : ProtocolId)
    (methods : List MethodDecl) : Prop :=
  Ext.protocolExt p methods ∈ π.extensions

/--
クラス拡張の検索。

クラス c に対する、指定されたプロトコル群と
メソッド群を持つ拡張宣言がプログラム π に含まれることを表す。
-/
def HasClassExtension
    (π : Program) (c : ClassId)
    (protocols : List ProtocolId)
    (methods : List MethodDecl) : Prop :=
  Ext.classExt c protocols methods ∈ π.extensions

/-! ## 型付け判断の例 -/

/--
例の型環境。

変数 xId が fooTy 型を持つとする。
-/
def exampleEnv : TypeEnv :=
  [(xId, fooTy)]

/--
変数の型付けの例：

Γ ⊢ x : Foo

exampleEnv から xId の型 fooTy を検索できることを使い、
変数の型付け判断を証明する。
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

#check HasProtocolDecl
#check HasClassDecl
#check HasProtocolExtension
#check HasClassExtension

end FSSwift
