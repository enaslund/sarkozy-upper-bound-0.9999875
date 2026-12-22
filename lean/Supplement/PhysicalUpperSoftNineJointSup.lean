module

public import Supplement.PhysicalUpperSoftNineWeights

/-! Pointwise domination of the uncorrected joint law by the product
of its two actual marginals. Only occupied cross edges contribute a factor two. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
open Finset Sarkozy.Cuts Sarkozy.Labellings Sarkozy.SpectralC Sarkozy.F7Repair Sarkozy.UpperComparison Sarkozy.Extraction
variable {p : ℕ} [Fact p.Prime] {k : Fin 3}

theorem channel_sup (D : Coeff) (h : ∀ i j,|D i j|≤1) (x y : I → ZMod p) :
    channelH D x y≤(2:ℝ)^(occupied D).card := by
  rw [cross_kernel]
  by_cases dis : ∀ i j,x i≠y j
  · rw [ite_eq_left dis,one_mul]
    let f := fun e : I × I => cross D x y e.1 e.2
    have bounds (e : I × I) : 0≤ f e ∧ f e≤2 := by
      have a : |(D e.1 e.2:ℝ)|≤1 := by exact_mod_cast h e.1 e.2
      have b := mul_le_mul a (abs_chiRe_le (y e.2-x e.1)) (abs_nonneg _) zero_le_one
      rw [←abs_mul,one_mul] at b
      obtain ⟨lo,hi⟩ := abs_le.mp b
      dsimp only [f,cross]
      constructor <;> linarith
    have full : (∏ i,∏ j,cross D x y i j)=∏ e,f e := (Fintype.prod_prod_type f).symm
    rw [full]
    change (∏ e,f e)≤_
    have eq : (∏ e ∈ occupied D,f e)=∏ e,f e :=
      prod_subset (subset_univ _) fun e _ hno => by
        have z : D e.1 e.2=0 := by simpa [occupied] using hno
        simp [f,cross,z]
    rw [←eq]
    exact (prod_le_prod₀ (fun e _ => (bounds e).1) (fun e _ => (bounds e).2)).trans_eq (by simp)
  · rw [ite_eq_right dis,zero_mul]
    positivity

def supportSize (k : Fin 3) : ℕ := ![19,18,13] k

theorem new_size (k : Fin 3) (φ : Pat (st k)) (changed : upperFate (ordinary (st k) φ)=.changed) :
    (occupied (new φ)).card=supportSize k := by fin_cases k <;> revert φ changed <;> decide +kernel

noncomputable def supPrice (p : ℕ) (k : Fin 3) : ℝ :=
  Real.sqrt ((2:ℝ)^(supportSize k)/(1-massError p (newTraceTable k) (newRestPrice k)))/newFloor p k

theorem physical_joint_sup (hp : 2^47≤ p) (h3 : p%4=3) (w : Target.Weil) (h4 : FourCycleBound p)
    (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (hn₂ : (injLabellings (ZMod p) (G k (Fin 2))).Nonempty)
    (φ : Pat (st k)) (changed : upperFate (ordinary (st k) φ)=.changed) (x y : HalfSpace p k) :
    let ν := rawPair hn φ w hp
    ν.weight (x,y)≤ supPrice p k^2*mX ν x*mY ν y := by
  let ν := rawPair hn φ w hp
  let μ := graphLaw _ hn
  let z := normalizer hn φ
  let zlo := 1-massError p (newTraceTable k) (newRestPrice k)
  let d := newFloor p k
  let n := (2:ℝ)^supportSize k
  have err := channel_errors hp k true
  change massError p (newTraceTable k) (newRestPrice k)≤1/500000 at err
  have floor : 0< zlo := by dsimp [zlo]; linarith
  have mass : zlo≤ z := (physical_normalized_bounds hp h3 (weilBound_of_target w p (by omega)) h4 hn φ changed).2.1.trans_eq (new_mass_eq hn φ)
  have nz : 0≤ n := by positivity
  have cut := channel_sup (new φ) (new_edges k φ) (reader p k x) (reader p k y)
  rw [new_size k φ changed] at cut
  have bd : rawKernel φ (x,y)≤ n := by rw [raw_chart]; exact cut
  obtain ⟨_,dp,bounds⟩ := physical_weight_bounds hp h3 w h4 hn hn₂ φ changed
  have bx : μ.weight x≤ mX ν x/d := (le_div_iff₀ dp).mpr (bounds x).2.1.1
  have by' : μ.weight y≤ mY ν y/d := (le_div_iff₀ dp).mpr (bounds y).2.2.1
  have norm : supPrice p k^2=(n/zlo)/d^2 := by
    change (Real.sqrt (n/zlo)/d)^2=_
    rw [div_pow,Real.sq_sqrt (div_nonneg nz floor.le)]
  dsimp only
  rw [raw_weight]
  change μ.weight x*μ.weight y*rawKernel φ (x,y)/z≤_
  have small := (div_le_div_of_nonneg_right bd (floor.trans_le mass).le).trans (div_le_div_of_nonneg_left nz floor mass)
  calc _ = (μ.weight x*μ.weight y)*(rawKernel φ (x,y)/z) := by ring
       _ ≤ (μ.weight x*μ.weight y)*(n/zlo) := mul_le_mul_of_nonneg_left small (mul_nonneg (μ.nonneg _) (μ.nonneg _))
       _ ≤ (mX ν x/d*(mY ν y/d))*(n/zlo) := mul_le_mul_of_nonneg_right
          (mul_le_mul bx by' (μ.nonneg _) (div_nonneg (mX_nonneg ..) dp.le)) (div_nonneg nz floor.le)
       _ = _ := by rw [norm]; ring

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
