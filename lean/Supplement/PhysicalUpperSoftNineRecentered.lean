module

public import Supplement.PhysicalUpperSoftNineCentered

/-! Centering with respect to the marginals of the physical channel while
preserving the translation-invariant estimate on the centered pair. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.Extraction Sarkozy.Labellings Sarkozy.SpectralC Sarkozy.UpperComparison
variable {p : ℕ} [Fact p.Prime] {k : Fin 3}

private theorem recenter_form {X : Type*} [Fintype X] (μ : FiniteLaw X) (K : X → X → ℝ)
    {a u : ℝ} (ha : 0≤a) (hm : kmass μ K=1)
    (hL : nrm μ (fun x => rowFun μ K x-1)≤u) (hR : nrm μ (fun y => rowFun μ (fun y x => K x y) y-1)≤u)
    (f g : X → ℝ) (hf : ip μ f (rowFun μ K)=0) (hg : ip μ (rowFun μ (fun y x => K x y)) g=0)
    (hc : |kernelForm μ μ K (center μ f) (center μ g)|≤a*nrm μ (center μ f)*nrm μ (center μ g)) :
    |kernelForm μ μ K f g|≤(a+u^2)*nrm μ f*nrm μ g := by
  let L := rowFun μ K
  let R := rowFun μ (fun y x => K x y)
  rw [kmass_eq_kernelForm] at hm
  rw [recentering_identity μ μ (kernelForm μ μ K) L R hm
    (kernelForm_one_right μ μ K) (kernelForm_one_left μ μ K) hf hg]
  have left := (abs_ip_le μ (fun x => L x-1) (center μ f)).trans
    (mul_le_mul_of_nonneg_right hL (nrm_nonneg ..))
  have right := (abs_ip_le μ (fun y => R y-1) (center μ g)).trans
    (mul_le_mul_of_nonneg_right hR (nrm_nonneg ..))
  have hu := (nrm_nonneg ..).trans hL
  have hprod := mul_le_mul left right (abs_nonneg _) (mul_nonneg hu (nrm_nonneg ..))
  rw [←abs_mul] at hprod
  apply ((abs_sub ..).trans (add_le_add hc hprod)).trans
  calc _ = (a+u^2)*(nrm μ (center μ f)*nrm μ (center μ g)) := by ring
       _ ≤ (a+u^2)*(nrm μ f*nrm μ g) := mul_le_mul_of_nonneg_left
              (mul_le_mul (nrm_center_le μ f) (nrm_center_le μ g) (nrm_nonneg ..) (nrm_nonneg ..))
              (add_nonneg ha (sq_nonneg _))
       _ = _ := by ring

noncomputable abbrev normalizedKernel {X : Type*} [Fintype X] (μ : FiniteLaw X) (H : X → X → ℝ) :=
  fun x y => H x y/kmass μ H

noncomputable def marginalPrice (p : ℕ) (prices : ℚ × ℚ × ℚ) (n : ℕ) :=
  marginalError p prices n/(1-massError p prices n)

def MarginalMeanZero {X : Type*} [Fintype X] (μ : FiniteLaw X) (K : X → X → ℝ) (f g : X → ℝ) : Prop :=
  ip μ f (rowFun μ K)=0 ∧ ip μ (rowFun μ (fun y x => K x y)) g=0

def ActualCenteredPrices (μ : FiniteLaw (I → ZMod p)) (D : Coeff) (prices : ℚ × ℚ × ℚ) (n : ℕ)
    (a : ℝ) : Prop :=
  let K := normalizedKernel μ (channelH D)
  ∀ f g,MarginalMeanZero μ K f g →
    |kernelForm μ μ K f g|≤(a+(marginalPrice p prices n)^2)*nrm μ f*nrm μ g ∧
    (ShiftInvariant f → ShiftInvariant g →
    |kernelForm μ μ K f g|≤((n/p:ℝ)/(1-massError p prices n)+(marginalPrice p prices n)^2)*nrm μ f*nrm μ g)

private theorem actualCentered (μ : FiniteLaw (I → ZMod p)) (D : Coeff) (prices : ℚ × ℚ × ℚ) (n : ℕ) (a : ℝ)
    (ha : 0≤a) (den : 0<1-massError p prices n)
    (m : NormalizedBounds μ D prices n)
    (b : ∀ f g,μ.expect f=0 → μ.expect g=0 →
       |kernelForm μ μ (normalizedKernel μ (channelH D)) f g|≤a*nrm μ f*nrm μ g) :
    ActualCenteredPrices μ D prices n a := by
  let K := normalizedKernel μ (channelH (p:=p) D)
  have h11 : kmass μ K=1 := by
    rw [kmass_eq_kernelForm,PositiveRoots.Layer.kernelForm_div_const,←kmass_eq_kernelForm,div_self (den.trans_le m.1).ne']
  intro f g h
  constructor
  · exact recenter_form μ K ha h11 m.2.2.1 m.2.2.2.1 f g h.1 h.2 (b _ _ (expect_center ..) (expect_center ..))
  · intro hf hg
    have invari (v : (I → ZMod p) → ℝ) (hv : ShiftInvariant v) : ShiftInvariant (center μ v) := by
      intro c x
      simp only [center,hv c x]
    exact recenter_form μ K (div_nonneg (by positivity) den.le) h11 m.2.2.1 m.2.2.2.1 f g h.1 h.2
      (m.2.2.2.2 _ _ (invari _ hf) (invari _ hg) (expect_center ..) (expect_center ..))

theorem physical_recentered_prices (hp : 2^47≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (φ : Pat (st k)) (hc : upperFate (ordinary (st k) φ)=.changed) :
    ActualCenteredPrices (halfLaw hn) (old k) (oldTraceTable k) (oldRestPrice k)
      (centeredPrice p k 4 (oldRestPrice k) (oldTraceTable k)) ∧
    ActualCenteredPrices (halfLaw hn) (new φ) (newTraceTable k) (newRestPrice k)
      (centeredPrice p k (4+(cap k false:ℝ)+(cap k true:ℝ)) (newRestPrice k) (newTraceTable k)) := by
  obtain ⟨m₀,m₁⟩ := physical_normalized_bounds hp h3 w h4 hn φ hc
  have oldDen : 0<1-massError p (oldTraceTable k) (oldRestPrice k) := by
    have e := channel_errors hp k false
    change massError p (oldTraceTable k) (oldRestPrice k)≤1/500000 at e
    linarith
  have newDen : 0<1-massError p (newTraceTable k) (newRestPrice k) := by
    have e := channel_errors hp k true
    change massError p (newTraceTable k) (newRestPrice k)≤1/500000 at e
    linarith
  have r := (Frame.radius hp).1
  have ca : 0≤(cap k false:ℝ) := by exact_mod_cast (cap_pos k false).le
  have cb : 0≤(cap k true:ℝ) := by exact_mod_cast (cap_pos k true).le
  constructor
  · apply actualCentered _ _ _ _ _ (by unfold centeredPrice; positivity) oldDen m₀
    exact fun f g hf hg => (physical_centered_prices hp h3 w h4 hn φ hc f g hf hg).1
  · apply actualCentered _ _ _ _ _ (by unfold centeredPrice; positivity) newDen m₁
    exact fun f g hf hg => (physical_centered_prices hp h3 w h4 hn φ hc f g hf hg).2

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
