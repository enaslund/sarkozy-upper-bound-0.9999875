module
public import Supplement.PhysicalUpperLineDenseLowMixture
import all Supplement.PhysicalUpperLineDenseHighSigned

/-! Signed RL comparison on the observed tests and the old physical marginal. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low
open Finset Sarkozy.Labellings Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.PartVRecords Sarkozy.Cuts
open Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.SpectralD.StarMatrix Sarkozy.Recentering Sarkozy.UpperComparison
open Sarkozy.F7Repair UpperPrime.EL.Observed
set_option exponentiation.threshold 2048
variable {X : Type*} [Fintype X]
variable {p : ℕ} [Fact p.Prime]
open High Sarkozy.Extraction WeakExtraction
private theorem chart_to_old (s : Bool) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) (G s)).Nonempty) (hn₂ : (injLabellings (ZMod p) (fullGraph s)).Nonempty)
    (hp : P3≤p) (f : (I → ZMod p) → ℝ) : nrm (halfLaw hn) f ≤ (1.0002)*nrm (oldMarginal hn₂) f := by
  let μ := halfLaw hn
  let m := oldMarginal hn₂
  let c : ℝ := 1.0002
  have cpos : 0≤c := by dsimp [c]; norm_num
  have density (x) : μ.weight x ≤ c^2*m.weight x := by
    by_cases hx : x∈injLabellings (ZMod p) (halfGraph s)
    · have den:=old_Z hp h3 w hn
      have ratio := Rates.ratio hp (Rates.old_row hp h3 w hn x hx) den
        (by norm_num) (by norm_num : (0:ℝ)≤3510) (by norm_num) (by norm_num)
      have bound : (0.9997:ℝ)≤Insertion.row (halfLaw hn) (original s) x false / Insertion.normalizer (halfLaw hn) (original s) :=
        le_trans (by linarith only [(Rates.radius hp).2]) ratio.1
      have k := mul_le_mul_of_nonneg_left bound (μ.nonneg x)
      rw [←Insertion.old_weight hn hn₂ h3] at k
      have b := mul_le_mul_of_nonneg_left k (sq_nonneg c)
      apply le_trans _ b
      have nn := μ.nonneg x
      dsimp only [c]
      linarith only [nn]
    · rw [show μ.weight x=0 from ite_eq_right hx]
      exact mul_nonneg (sq_nonneg c) (m.nonneg _)
  apply le_of_sq_le_sq _ (mul_nonneg cpos (nrm_nonneg ..))
  simp only [mul_pow,nrm_sq_expect,FiniteLaw.expect,mul_sum]
  exact sum_le_sum fun x _=> (mul_le_mul_of_nonneg_right (density x) (sq_nonneg (f x))).trans_eq (by ring)

theorem physical_signed (hp : P3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) (G (isRL 2))).Nonempty) (hn₂ : (injLabellings (ZMod p) (fullGraph (isRL 2))).Nonempty)
    (D : ComponentEstimates 2 hp h3 w hn hn₂)
    (certificate : ∀ a u v, |High.form (halfLaw hn) (nonstar (component 2 a)) u v|≤
      (2007000/(p:ℝ))*nrm (halfLaw hn) u*nrm (halfLaw hn) v)
    (f g : (I → ZMod p) → ℝ) (of' : Observable observedSites (fun x=>(f x:ℂ)))
    (og : Observable observedSites (fun x=>(g x:ℂ))) (sk : Bool) :
    let m := oldMarginal hn₂
    let Q := correctedMixture 2 hp h3 w hn hn₂ D
    let O := oldPair hn₂
    let Δ := fun f g=>paired Q f g-paired O f g
    |signed sk (Δ f g) (Δ g f)| ≤ rp p*((cap 2 false sk:ℝ)-(rebate 2 sk:ℝ)+9/40)*nrm m f*nrm m g := by
  let μ := halfLaw hn
  let m := oldMarginal hn₂
  let Q := correctedMixture 2 hp h3 w hn hn₂ D
  let O := oldPair hn₂
  let K := mixtureStars (p:=p) (data 2 false)
  let P : ℝ := (cap 2 false sk:ℝ)-(rebate 2 sk:ℝ)
  let err : ℝ := 28/125
  have ml : margX Q=m := law_ext (fun x=>(correctedMixture_marginals 2 hp h3 w hn hn₂ D x).1)
  have mr : margY Q=m := law_ext (fun x=>(correctedMixture_marginals 2 hp h3 w hn hn₂ D x).2)
  have left (u : (I → ZMod p) → ℝ) : Q.expect (fun z=>u z.1)=O.expect (fun z=>u z.1) :=
    (expect_fst Q u).trans ((congrArg (fun M=>FiniteLaw.expect M u) (ml.trans (oldPair_marginals hn₂).1.symm)).trans (FiniteLaw.expect_map _ _ _))
  have right (u : (I → ZMod p) → ℝ) : Q.expect (fun z=>u z.2)=O.expect (fun z=>u z.2) :=
    (expect_snd Q u).trans ((congrArg (fun M=>FiniteLaw.expect M u) (mr.trans (oldPair_marginals hn₂).2.symm)).trans (FiniteLaw.expect_map _ _ _))
  have rr := (Rates.radius hp).1
  have rem (u v') : |paired Q u v'-paired O u v'-form μ K (center μ u) (center μ v')|≤err*rp p*nrm μ u*nrm μ v' := by
    rw [←centered_pair μ Q O left right u v']
    have k := Low.mixture_star hp h3 w hn hn₂ D certificate (center μ u) (center μ v') (expect_center ..) (expect_center ..)
    exact k.trans (mul_le_mul (mul_le_mul_of_nonneg_left (nrm_center_le ..) (mul_nonneg (by norm_num) rr)) (nrm_center_le ..) (nrm_nonneg ..)
      (mul_nonneg (mul_nonneg (by norm_num) rr) (nrm_nonneg ..)))
  have rev := rem g f
  rw [mul_right_comm (err*rp p)] at rev
  have h := signed_error sk (rem f g) rev (leading 2 hp h3 w hn f g of' og sk)
  let c : ℝ := 1.0002
  have hP : (0:ℝ)≤P ∧ P≤2 := by
    have H : ∀ (a : Fin 3) (sk : Bool), (0:ℚ)≤cap a false sk-rebate a sk ∧ cap a false sk-rebate a sk≤2 := by decide +kernel
    dsimp only [P]
    exact_mod_cast H 2 sk
  have pr : 0≤rp p*(P+err) := mul_nonneg rr (add_nonneg hP.1 (by norm_num [err]))
  have norm := mul_le_mul (Low.chart_to_old _ h3 w hn hn₂ hp f) (Low.chart_to_old _ h3 w hn hn₂ hp g)
    (nrm_nonneg ..) (mul_nonneg (by norm_num) (nrm_nonneg ..))
  have coeff : (P+err)*c^2≤P+9/40 := by dsimp [err,c]; linarith only [hP.2]
  apply h.trans
  change rp p*P*nrm μ f*nrm μ g+err*rp p*nrm μ f*nrm μ g≤rp p*(P+9/40)*nrm m f*nrm m g
  calc _ = rp p*(P+err)*(nrm μ f*nrm μ g) := by ring
       _ ≤ rp p*(P+err)*(c*nrm m f*(c*nrm m g)) := mul_le_mul_of_nonneg_left norm pr
       _ = rp p*((P+err)*c^2)*nrm m f*nrm m g := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left coeff rr) (nrm_nonneg ..)) (nrm_nonneg ..)


end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low
