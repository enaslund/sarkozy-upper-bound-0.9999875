module

public import Supplement.PhysicalUpperLineDenseTables

/-! Clear the fixed rational denominators before replaying the two
mixture Gram matrices. The integer dot products and subset generating
products use the physically checked graph tables. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge
open Finset Nine.Soft
abbrev Term := Fin 5 × Bool

def integerFactor (v : Fin 3) : Fin 5→ℤ :=
  ![![-1000000,200000,200000,100000,500000],![-1000000,290450,1,233954,475595],
    ![-1000000,1000000,0,0,0]] v

def charge (v : Fin 3) (sk : Bool) (t : Term) := if sk && t.2 then -integerFactor v t.1 else integerFactor v t.1

def integerVec (v : Fin 3) (vis : Bool) (a : Term) (i j : Fin (width vis)) : ℤ :=
  let T := graphTable v a.1
  if a.2 then -T[(index vis i).val][(index vis j).val] else T[(index vis j).val][(index vis i).val]

private theorem coeff_eq : ∀ v vis sk t,(cached v vis).coeff sk t=(charge v sk t:ℚ)/2000000 := by decide +kernel

private theorem vec_eq (v : Fin 3) (vis : Bool) (t : Term) (i j : Fin (width vis)) :
    (cached v vis).vec t i j=(integerVec v vis t i j:ℚ)/10 := by
  cases t with | mk a b => cases b <;> simp [Data.vec,cached,integerVec,PSD.entry,neg_div]

def productNumerator {n : ℕ} (a b : Fin n→ℤ) : ℤ :=
  100*(∏ j,(100+a j*b j))-100^(n+1)-100^n*(∑ j,a j*b j)

private theorem product_eq {n : ℕ} (a b : Fin n→ℤ) :
    productGram (fun j=>(a j:ℚ)/10) (fun j=>(b j:ℚ)/10) =
      (productNumerator a b:ℚ)/(100^(n+1):ℚ) := by
  unfold productGram productNumerator
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_add,Int.cast_ofNat,Int.cast_pow,Int.cast_prod,Int.cast_sum]
  have h (j) : 1+(a j:ℚ)/10*((b j:ℚ)/10)=(100+(a j:ℚ)*b j)/100 := by ring
  have d (j) : (a j:ℚ)/10*((b j:ℚ)/10)=(a j*b j:ℚ)/100 := by ring
  simp_rw [h]
  rw [Finset.prod_div_distrib]
  simp only [d,prod_const,card_univ,Fintype.card_fin,←sum_div,pow_succ]
  field_simp

def integerGram (v : Fin 3) (vis sk : Bool) (i j : Fin (width vis)) : ℤ :=
  ∑ a : Term, ∑ b : Term,charge v sk a*charge v sk b*
    productNumerator (integerVec v vis a i) (integerVec v vis b j)

def denominator (vis : Bool) : ℤ := 2000000^2*100^(width vis+1)

theorem gram_integer (v : Fin 3) (vis sk : Bool) (i j : Fin (width vis)) :
    gram (cached v vis) sk i j=(integerGram v vis sk i j:ℚ)/(denominator vis:ℚ) := by
  unfold gram integerGram denominator
  push_cast
  simp only [sum_div,coeff_eq]
  refine sum_congr rfl fun a _=>sum_congr rfl fun b _=>?_
  have vec (q : Term) (k : Fin (width vis)) : (cached v vis).vec q k=fun l=>(integerVec v vis q k l:ℚ)/10 :=
    funext (vec_eq v vis q k)
  rw [vec a,vec b,product_eq]
  ring

end Sarkozy.RecordInduction.UpperRepair.DenseMerge
