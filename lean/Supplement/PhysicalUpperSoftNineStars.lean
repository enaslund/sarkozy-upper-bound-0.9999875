module

public import Supplement.PhysicalUpperSoftNineLaw
public import Supplement.PhysicalUpperSoftNinePSD
public import Supplement.SelectedUpperStarSupportGram

/-! Signed differences of the complete old and softened star dictionaries
for DD, DS and SD. Every leaf-set inner product is evaluated by a product
over the nine sites, retaining all higher stars with their rational weights. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
open Finset Sarkozy.PartV Sarkozy.SpectralD.StarMatrix
open Sarkozy.RecordInduction.UpperPrime.SignedGram
open scoped BigOperators
abbrev I := Fin 9
abbrev Coeff := I → I → ℚ

def chart : (k : Fin 3) → Fin 9 ≃ Obj (st k)
  | 0 | 1 | 2 => (finProdFinEquiv (m:=3) (n:=3)).symm

def old (k : Fin 3) : Coeff := fun i j => signedEntry (st k) (chart k i) (chart k j)
def new {k : Fin 3} (φ : Pat (st k)) : Coeff := fun i j => softenedEntry k φ (chart k i) (chart k j)

def cap (k : Fin 3) (skew : Bool) : ℚ :=
  if skew then ![1.013,1.436,0.862] k else ![1.476,1.797,0.999] k

def vectors (O N : Coeff) (t : Fin 4) (i a : I) : ℚ :=
  ![N a i,O a i,-N i a,-O i a] t

def coeff (skew : Bool) : Fin 4 → ℚ :=
  let s : ℚ := if skew then -(1/2) else 1/2
  ![1/2,-(1/2),s,-s]

def leaf (O N : Coeff) (skew : Bool) (i : I) (S : Finset I) : ℚ :=
  ∑ t : Fin 4,coeff skew t*∏ a ∈ S,vectors O N t i a

def productGram (a b : I → ℚ) : ℚ :=
  (∏ j,(1+a j*b j))-1-∑ j,a j*b j

theorem productGram_eq (a b : I → ℚ) :
    productGram a b = ∑ S ∈ supports I,(∏ t ∈ S,a t)*∏ t ∈ S,b t := by
  rw [productGram,←nonsingleton_products (fun t => a t*b t)]
  exact sum_congr rfl fun _ _ => prod_mul_distrib

def gram (O N : Coeff) (skew : Bool) (i j : I) : ℚ :=
  ∑ t : Fin 4,∑ u : Fin 4,coeff skew t*coeff skew u*productGram (vectors O N t i) (vectors O N u j)

theorem gram_eq (O N : Coeff) (skew : Bool) (i j : I) :
    gram O N skew i j = ∑ S ∈ supports I,leaf O N skew i S*leaf O N skew j S := by
  unfold gram leaf
  simp only [productGram_eq,mul_sum,sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun S _ => ?_
  ring

def realTest (O N : Coeff) (k : ℚ) (skew sign : Bool) : PSD.Table 18 :=
  let T : PSD.Table 9 := Vector.ofFn fun i => Vector.ofFn fun j => gram O N skew i j / k
  let d : Coeff := fun i j => N i j-O i j
  let s : ℚ := if sign then 1 else -1
  Vector.ofFn fun ii => Vector.ofFn fun jj =>
    let x : Fin 2 × I := finProdFinEquiv.symm ii
    let y : Fin 2 × I := finProdFinEquiv.symm jj
    let a := x.2
    let b := y.2
    if x.1=y.1 then (if a=b then k else 0)-PSD.entry T a b+
      (if skew then s*(d a b+d b a)/2 else 0)
    else if skew then 0 else (if x.1=0 then -s else s)*(d a b-d b a)/2

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
