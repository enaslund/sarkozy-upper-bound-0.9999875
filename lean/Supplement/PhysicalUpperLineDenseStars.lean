module

public import Supplement.PhysicalUpperLineDenseGeometry
public import Supplement.PhysicalUpperSoftNineRealification

/-! The dense comparison uses the star of each mixture component before
averaging. The leaf Gram includes all common supports of size at least two,
and specializes to the visible principal submatrix by restricting its sites. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge
open Finset Sarkozy.SpectralD.StarMatrix Sarkozy.RecordInduction.UpperPrime.SignedGram
open Nine.Soft
variable {n : ℕ}

structure Data (n : ℕ) where
  matrix : Fin 5 → PSD.Table n
  factor : Fin 5 → ℚ

def Data.vec (D : Data n) (t : Fin 5 × Bool) (i j : Fin n) : ℚ :=
  if t.2 then -PSD.entry (D.matrix t.1) i j else PSD.entry (D.matrix t.1) j i

def Data.coeff (D : Data n) (skew : Bool) (t : Fin 5 × Bool) : ℚ :=
  (if skew && t.2 then -D.factor t.1 else D.factor t.1)/2

def Data.delta (D : Data n) (i j : Fin n) : ℚ :=
  ∑ a,D.factor a*PSD.entry (D.matrix a) i j

def leaf (D : Data n) (skew : Bool) (i : Fin n) (S : Finset (Fin n)) : ℚ :=
  ∑ t : Fin 5 × Bool,D.coeff skew t*∏ j ∈ S,D.vec t i j

def productGram (a b : Fin n → ℚ) : ℚ :=
  (∏ j,(1+a j*b j))-1-∑ j,a j*b j

theorem productGram_eq (a b : Fin n → ℚ) :
    productGram a b = ∑ S ∈ supports (Fin n),(∏ t ∈ S,a t)*∏ t ∈ S,b t := by
  rw [productGram,←nonsingleton_products (fun t => a t*b t)]
  exact sum_congr rfl fun _ _ => prod_mul_distrib

def gram (D : Data n) (skew : Bool) (i j : Fin n) : ℚ :=
  ∑ t : Fin 5 × Bool,∑ u : Fin 5 × Bool,
    D.coeff skew t*D.coeff skew u*productGram (D.vec t i) (D.vec u j)

theorem gram_eq (D : Data n) (skew : Bool) (i j : Fin n) :
    gram D skew i j = ∑ S ∈ supports (Fin n),leaf D skew i S*leaf D skew j S := by
  unfold gram leaf
  simp only [productGram_eq,mul_sum,sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun S _ => ?_
  ring

def schurTable (G Δ : PSD.Table n) (k : ℚ) (skew sign : Bool) : PSD.Table (2*n) :=
  let d := PSD.entry Δ
  let s : ℚ := if sign then 1 else -1
  Vector.ofFn fun ii => Vector.ofFn fun jj =>
    let x : Fin 2 × Fin n := finProdFinEquiv.symm ii
    let y : Fin 2 × Fin n := finProdFinEquiv.symm jj
    let a := x.2
    let b := y.2
    if x.1=y.1 then (if a=b then k else 0)-PSD.entry G a b/k+
      (if skew then s*(d a b+d b a)/2 else 0)
    else if skew then 0 else (if x.1=0 then -s else s)*(d a b-d b a)/2

def realTest (D : Data n) (k : ℚ) (skew sign : Bool) : PSD.Table (2*n) :=
  schurTable (Vector.ofFn fun i=>Vector.ofFn fun j=>gram D skew i j)
    (Vector.ofFn fun i=>Vector.ofFn fun j=>D.delta i j) k skew sign

abbrev width (visible : Bool) : ℕ := if visible then 12 else 18
def index (v : Bool) (i : Fin (width v)) : I :=
  ⟨i.val,lt_of_lt_of_le i.isLt (by cases v <;> decide)⟩

def data (v : Fin 3) (visible : Bool) : Data (width visible) where
  matrix a := Vector.ofFn fun i => Vector.ofFn fun j =>
    let x := index visible i
    let y := index visible j
    Fin.cases (original (isRL v) x y) (fun k => softened (isRL v) (beta v k) (transposeBeta v) x y) a
  factor := Fin.cases (-1) (weight v)

end Sarkozy.RecordInduction.UpperRepair.DenseMerge
