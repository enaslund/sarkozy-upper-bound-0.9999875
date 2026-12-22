module
public import Supplement.PhysicalUpperLineDenseLRMixture
public import Supplement.PhysicalUpperLineDenseLRTier
import all Supplement.PhysicalUpperLineDenseHighSigned

/-! Signed LR comparison on the observed tests and the old physical marginal. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.LR
open Finset Sarkozy.Labellings Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.PartVRecords Sarkozy.Cuts
open Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.SpectralD.StarMatrix Sarkozy.Recentering Sarkozy.UpperComparison
open Sarkozy.F7Repair UpperPrime.EL.Observed
set_option exponentiation.threshold 2048
variable {X : Type*} [Fintype X]
variable {p : ℕ} [Fact p.Prime]
open High Sarkozy.Extraction WeakExtraction
open Sarkozy.RecordInduction.Selected.Repair.DenseRecords
open Sarkozy.RecordInduction.Selected.Repair.DenseRecords.LRTier
private theorem radius_tier {p : ℕ} (t : Tier) (big : cutoff t≤p) : 0≤rp p ∧ rp p≤1/(LRTier.denom t:ℝ) := by
  have p0 : 0≤(p:ℝ) := Nat.cast_nonneg _
  have d0 : 0<(LRTier.denom t:ℝ) := by cases t <;> norm_num [LRTier.denom]
  have h : (LRTier.denom t:ℝ)^2≤p := by exact_mod_cast big
  have sq:=(Real.le_sqrt d0.le p0).mpr h
  exact ⟨by unfold rp; positivity,by rw [rp,←one_div]; exact one_div_le_one_div_of_le d0 sq⟩

private theorem chart_to_old (s : Bool) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) (G s)).Nonempty) (hn₂ : (injLabellings (ZMod p) (fullGraph s)).Nonempty)
    (hp : P3≤p) (t : Tier) (big : cutoff t≤p) (f : (I → ZMod p) → ℝ) : nrm (halfLaw hn) f ≤ (LRTier.chart t:ℝ)*nrm (oldMarginal hn₂) f := by
  let μ := halfLaw hn
  let m := oldMarginal hn₂
  let c : ℝ := LRTier.chart t
  have cpos : 0≤c := by cases t <;> norm_num [c,LRTier.chart]
  have density (x) : μ.weight x ≤ c^2*m.weight x := by
    by_cases hx : x∈injLabellings (ZMod p) (halfGraph s)
    · have den:=old_Z hp h3 w hn
      have ratio := Rates.ratio hp (Rates.old_row hp h3 w hn x hx) den
        (by norm_num) (by norm_num : (0:ℝ)≤3510) (by norm_num) (by norm_num)
      have hscalar : (1:ℝ)≤c^2*(1-3510*rp p) := by
        have rt:=(radius_tier t big).2
        cases t <;> norm_num [c,LRTier.chart,LRTier.denom] at rt ⊢ <;> linarith only [rt]
      have k := mul_le_mul_of_nonneg_left ratio.1 (μ.nonneg x)
      rw [←Insertion.old_weight hn hn₂ h3] at k
      have bound:=mul_le_mul_of_nonneg_left hscalar (μ.nonneg x)
      apply le_trans _ (mul_le_mul_of_nonneg_left k (sq_nonneg c))
      simpa only [mul_one,mul_left_comm] using bound
    · rw [show μ.weight x=0 from ite_eq_right hx]
      exact mul_nonneg (sq_nonneg c) (m.nonneg _)
  apply le_of_sq_le_sq _ (mul_nonneg cpos (nrm_nonneg ..))
  simp only [mul_pow,nrm_sq_expect,FiniteLaw.expect,mul_sum]
  exact sum_le_sum fun x _=> (mul_le_mul_of_nonneg_right (density x) (sq_nonneg (f x))).trans_eq (by ring)

theorem physical_signed (v : Fin 3) (sv : isRL v=false) (hp : P3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) (G (isRL v))).Nonempty) (hn₂ : (injLabellings (ZMod p) (fullGraph (isRL v))).Nonempty)
    (t : Tier) (big : cutoff t≤p) (D : ComponentEstimates v hp h3 w hn hn₂)
    (f g : (I → ZMod p) → ℝ) (of' : Observable observedSites (fun x=>(f x:ℂ)))
    (og : Observable observedSites (fun x=>(g x:ℂ))) (sk : Bool) :
    let m := oldMarginal hn₂
    let Q := correctedMixture v hp h3 w hn hn₂ D
    let O := oldPair hn₂
    let Δ := fun f g=>paired Q f g-paired O f g
    |signed sk (Δ f g) (Δ g f)| ≤ rp p*((cap v false sk:ℝ)-(rebate v sk:ℝ)+(LRTier.allowance t:ℝ))*nrm m f*nrm m g := by
  let μ := halfLaw hn
  let m := oldMarginal hn₂
  let Q := correctedMixture v hp h3 w hn hn₂ D
  let O := oldPair hn₂
  let K := mixtureStars (p:=p) (data v false)
  let P : ℝ := (cap v false sk:ℝ)-(rebate v sk:ℝ)
  let err : ℝ := LRTier.residual t
  have ml : margX Q=m := law_ext (fun x=>(correctedMixture_marginals v hp h3 w hn hn₂ D x).1)
  have mr : margY Q=m := law_ext (fun x=>(correctedMixture_marginals v hp h3 w hn hn₂ D x).2)
  have left (u : (I → ZMod p) → ℝ) : Q.expect (fun z=>u z.1)=O.expect (fun z=>u z.1) :=
    (expect_fst Q u).trans ((congrArg (fun M=>FiniteLaw.expect M u) (ml.trans (oldPair_marginals hn₂).1.symm)).trans (FiniteLaw.expect_map _ _ _))
  have right (u : (I → ZMod p) → ℝ) : Q.expect (fun z=>u z.2)=O.expect (fun z=>u z.2) :=
    (expect_snd Q u).trans ((congrArg (fun M=>FiniteLaw.expect M u) (mr.trans (oldPair_marginals hn₂).2.symm)).trans (FiniteLaw.expect_map _ _ _))
  have rr := (Rates.radius hp).1
  have rem (u v') : |paired Q u v'-paired O u v'-form μ K (center μ u) (center μ v')|≤err*rp p*nrm μ u*nrm μ v' := by
    rw [←centered_pair μ Q O left right u v']
    have k := LR.mixture_star v sv hp h3 w hn hn₂ D (center μ u) (center μ v') (expect_center ..) (expect_center ..)
    have gate : 1694000*(rp p)^2≤err*rp p := by
      have rt:=radius_tier t big
      have q:=mul_le_mul_of_nonneg_right rt.2 rt.1
      cases t <;> norm_num [err,LRTier.residual,LRTier.denom] at q ⊢ <;> nlinarith only [q,rt.1]
    have next:=k.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right gate (nrm_nonneg ..)) (nrm_nonneg ..))
    have e0 : 0≤err := by cases t <;> norm_num [err,LRTier.residual]
    exact next.trans (mul_le_mul (mul_le_mul_of_nonneg_left (nrm_center_le ..) (mul_nonneg e0 rr)) (nrm_center_le ..) (nrm_nonneg ..)
      (mul_nonneg (mul_nonneg e0 rr) (nrm_nonneg ..)))
  have rev := rem g f
  rw [mul_right_comm (err*rp p)] at rev
  have h := signed_error sk (rem f g) rev (leading v hp h3 w hn f g of' og sk)
  let c : ℝ := LRTier.chart t
  have hP : (0:ℝ)≤P ∧ P≤2 := by
    have H : ∀ (a : Fin 3) (sk : Bool), (0:ℚ)≤cap a false sk-rebate a sk ∧ cap a false sk-rebate a sk≤2 := by decide +kernel
    dsimp only [P]
    exact_mod_cast H v sk
  have pr : 0≤rp p*(P+err) := mul_nonneg rr (add_nonneg hP.1 (by cases t <;> norm_num [err,LRTier.residual]))
  have norm := mul_le_mul (LR.chart_to_old _ h3 w hn hn₂ hp t big f) (LR.chart_to_old _ h3 w hn hn₂ hp t big g)
    (nrm_nonneg ..) (mul_nonneg (by cases t <;> norm_num [LRTier.chart]) (nrm_nonneg ..))
  have coeff : (P+err)*c^2≤P+(LRTier.allowance t:ℝ) := by cases t <;> norm_num [err,c,LRTier.chart,LRTier.residual,LRTier.allowance] <;> linarith only [hP.2]
  apply h.trans
  change rp p*P*nrm μ f*nrm μ g+err*rp p*nrm μ f*nrm μ g≤rp p*(P+(LRTier.allowance t:ℝ))*nrm m f*nrm m g
  calc _ = rp p*(P+err)*(nrm μ f*nrm μ g) := by ring
       _ ≤ rp p*(P+err)*(c*nrm m f*(c*nrm m g)) := mul_le_mul_of_nonneg_left norm pr
       _ = rp p*((P+err)*c^2)*nrm m f*nrm m g := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left coeff rr) (nrm_nonneg ..)) (nrm_nonneg ..)


end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.LR
