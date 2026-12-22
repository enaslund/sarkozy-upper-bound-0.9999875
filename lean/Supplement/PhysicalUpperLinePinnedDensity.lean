module

public import Supplement.PhysicalUpperLineShiftLaw
public import Supplement.SelectedUpperRowCountRatios

/-! Completion of the six observed CL coordinates in the original
36-label graph. An explicit extension order gives a relative count ratio
of at most 1.00046 throughout the finite upper-prime range. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.ConstantLine
open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.RecordInduction.UpperPrime.RowCounts

abbrev V := Fin 3 × ZMod 6 × Fin 2
abbrev G := fieldGraph .E .L (Fin 2)
def take (j : ZMod 6) : V := (0,j,0)
def pins : Finset V := univ.image take

def order : List V := [(1,0,0),(2,2,0),(1,0,1),(2,2,1),(0,4,1),(1,4,0),(1,4,1),(2,0,0),(0,2,1),(2,0,1),(1,2,0),(2,4,0),(0,0,1),(1,2,1),(2,4,1),(1,1,0),(2,3,0),(1,1,1),(2,3,1),(0,5,1),(1,5,0),(1,5,1),(2,1,0),(0,3,1),(2,1,1),(1,3,0),(2,5,0),(0,1,1),(1,3,1),(2,5,1)]

private def deg (A : Finset V) (v : V) := (A.filter (fun u=>(u,v)∈G.E ∨ (v,u)∈G.E)).card
private def profile : Finset V → List V → List ℕ
  | _, [] => []
  | A,v::l => deg A v :: profile (insert v A) l
private def Acoef : ℕ → ℕ
  | 0 | 1 | 2 => 0
  | k+3 => k*2^(k+2)+2
private def factor (t : ℕ) : ℚ := 1+(2*(Acoef t:ℚ)+1)/11800000

private theorem order_spec :
    order.Nodup ∧ univ⊆pins∪order.toFinset ∧ order.all (fun v=>decide (v∉pins))=true ∧
    (profile pins order).all (·≤8)=true ∧ ((profile pins order).map factor).prod≤100046/100000 := by
  decide +kernel

private theorem step {q : ℝ} (hq : (2:ℝ)^47≤q) {t : ℕ} (ht : t≤8) :
    stepUpper q t ≤ (factor t:ℝ)*stepLower q 36 t := by
  have h0 : 0≤q := by linarith
  have hs : (11860000:ℝ)≤√q := (Real.le_sqrt (by norm_num) h0).mpr (by linarith)
  have hq' := Real.sq_sqrt h0
  have hc := mul_nonneg (sub_nonneg.mpr hs) (Real.sqrt_nonneg q)
  have f0 : (0:ℝ)≤(factor t:ℝ) := by unfold factor;push_cast;positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _) f0)
  interval_cases t <;> norm_num [stepUpper,softError,gradedA,gradedB,factor,Acoef] <;> nlinarith only [hq',hc,hs]

private theorem bound {q : ℝ} (hq : (2:ℝ)^47≤q) (A : Finset V) (l : List V)
    (ht : ∀t∈profile A l,t≤8) :
    upperProd G q A l≤(((((profile A l).map factor).prod:ℚ):ℝ))*lowerProd G q 36 A l := by
  induction l generalizing A with
  | nil => simp [profile,upperProd,lowerProd]
  | cons v l ih =>
    have s := step hq (ht _ (List.mem_cons_self ..))
    have L := ih (insert v A) (fun i hi=>ht _ (List.mem_cons_of_mem _ hi))
    have f0 : (0:ℝ)≤(factor (deg A v):ℝ) := by unfold factor;push_cast;positivity
    have h := mul_le_mul s L (upperProd_nonneg G (by linarith) _ _) (mul_nonneg f0 (le_max_left _ _))
    apply h.trans_eq
    change (_*_) * (_*_) = (((factor (deg A v)*((profile (insert v A) l).map factor).prod:ℚ):ℝ)) * (_*_)
    change ↑(factor (deg A v)) * stepLower q 36 (deg A v) * (_ * _) = _ * (stepLower q 36 (deg A v) * _)
    push_cast
    ring

theorem completion {p : ℕ} [Fact p.Prime] (hp : 2^47≤p) (w : WeilBound (ZMod p)) :
    CountRatio G pins p (100046/100000) := by
  obtain ⟨hn,hcover,hoff,hdeg,hq⟩ := order_spec
  have hpR : (2:ℝ)^47≤p := by exact_mod_cast hp
  intro x y hx hy
  have e z (hz : Feasible (ZMod p) G pins z) := extCount_bounds w G (n:=36) (by decide) order pins z hn
    (fun v=>by simpa only [mem_union,List.mem_toFinset] using hcover (mem_univ v))
    (fun v hv=>of_decide_eq_true (List.all_eq_true.mp hoff v hv)) hz
  have h1 := (e x hx).2
  have h2 := (e y hy).1
  rw [ZMod.card] at h1 h2
  have b := bound hpR pins order (fun t ht=>of_decide_eq_true (List.all_eq_true.mp hdeg t ht))
  have H : (((((profile pins order).map factor).prod:ℚ):ℝ))≤100046/100000 := by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hq
  exact h1.trans (b.trans ((mul_le_mul_of_nonneg_right H (lowerProd_nonneg ..)).trans (mul_le_mul_of_nonneg_left h2 (by norm_num))))

end Sarkozy.RecordInduction.UpperRepair.ConstantLine
