import TypeSystemsInLean.FSSwift.Syntax

namespace FSSwift.Examples

/- Example identifiers -/

def xId : Identifier := ⟨1⟩
def objId : Identifier := ⟨2⟩
def fooId : Identifier := ⟨3⟩
def argId : Identifier := ⟨4⟩

def objectClass : ClassId := ⟨0⟩
def fooClass : ClassId := ⟨1⟩

def printableProtocol : ProtocolId := ⟨1⟩

/- Example types -/

def fooTy : Ty :=
  Ty.classTy fooClass

def printableTy : Ty :=
  Ty.protocol [printableProtocol]

def functionTy : Ty :=
  Ty.fn [fooTy] fooTy

/- Example expressions -/

def exampleVar : Expr :=
  Expr.var xId

def exampleProp : Expr :=
  Expr.prop (Expr.var objId) xId

def exampleCall : Expr :=
  Expr.call
    (Expr.prop (Expr.var objId) fooId)
    [Expr.var xId]

def exampleCast : Expr :=
  Expr.cast (Expr.var objId) fooTy

def exampleForceCast : Expr :=
  Expr.forceCast (Expr.var objId) fooTy

def exampleInit : Expr :=
  Expr.init fooClass
    [(argId, Expr.var objId)]

/- Example declarations -/

def exampleProperty : PropDecl :=
  { name := xId, ty := fooTy }

def exampleMethod : MethodDecl :=
  {
    name := fooId
    params := [(xId, fooTy)]
    resultTy := fooTy
    body := Expr.var xId
  }

def exampleRequirement : MethodReq :=
  {
    name := fooId
    params := [(xId, fooTy)]
    resultTy := fooTy
  }

def exampleProtocol : Prot :=
  {
    name := printableProtocol
    inherits := []
    requirements := [exampleRequirement]
  }

def exampleClass : ClassDecl :=
  {
    name := fooClass
    superclass := objectClass
    conformsTo := [printableProtocol]
    properties := [exampleProperty]
    methods := [exampleMethod]
  }

def exampleProgramSyntax : Program :=
  {
    protocols := [exampleProtocol]
    classes := [exampleClass]
    extensions := []
    main := exampleCall
  }

example :
    signatureEquiv
      (.implementation exampleMethod)
      (.requirement exampleRequirement) := by
  constructor
  · rfl
  · rfl

/- Tests: inspect the types of the definitions -/

#check anyTy
#check fooTy
#check printableTy
#check functionTy

#check exampleVar
#check exampleProp
#check exampleCall
#check exampleCast
#check exampleForceCast
#check exampleInit

#check exampleProperty
#check exampleMethod
#check exampleRequirement
#check exampleProtocol
#check exampleClass
#check exampleProgramSyntax

end FSSwift.Examples
