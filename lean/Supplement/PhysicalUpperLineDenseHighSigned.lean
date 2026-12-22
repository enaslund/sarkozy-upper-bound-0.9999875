module

public import Supplement.PhysicalUpperLineDenseHighMixture

/-! The two signed physical changes on observed tests, with explicit transport
from the independent induced chart law to the actual old half marginal. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.High
open Finset Sarkozy.Labellings Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.PartVRecords Sarkozy.Cuts
open Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.SpectralD.StarMatrix Sarkozy.Recentering Sarkozy.UpperComparison
open Sarkozy.F7Repair UpperPrime.EL.Observed
set_option exponentiation.threshold 2048
variable {X : Type*} [Fintype X]
variable {p : ℕ} [Fact p.Prime]

noncomputable def signed (sk : Bool) (u v : ℝ) := if sk then (u-v)/2 else (u+v)/2

private theorem signed_error (sk : Bool) {a b x y c d : ℝ} (h : |a-x|≤d) (k : |b-y|≤d) (z : |signed sk x y|≤c) :
    |signed sk a b|≤c+d := by
  rcases abs_le.mp h with ⟨_,_⟩
  rcases abs_le.mp k with ⟨_,_⟩
  cases sk <;> simp only [signed,ite_true,Bool.false_eq_true,ite_false,abs_le] at z ⊢ <;> constructor <;> linarith

private theorem centered_pair (μ : FiniteLaw X) (Q O : FiniteLaw (X×X))
    (L : ∀ f : X → ℝ,Q.expect (fun z=>f z.1)=O.expect (fun z=>f z.1))
    (R : ∀ f : X → ℝ,Q.expect (fun z=>f z.2)=O.expect (fun z=>f z.2)) (f g : X → ℝ) :
    paired Q (center μ f) (center μ g)-paired O (center μ f) (center μ g)=paired Q f g-paired O f g := by
  have e (P : FiniteLaw (X×X)) : paired P (center μ f) (center μ g)=
     paired P f g-P.expect (fun z=>f z.1)*μ.expect g-μ.expect f*P.expect (fun z=>g z.2)+μ.expect f*μ.expect g := by
    simp only [paired,center,sub_mul,mul_sub,FiniteLaw.expect_sub,FiniteLaw.expect_mul_const,FiniteLaw.expect_const_mul,FiniteLaw.expect_const]
    ring
  rw [e Q,e O,L,R]
  ring

private theorem chart_to_old (s : Bool) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) (G s)).Nonempty) (hn₂ : (injLabellings (ZMod p) (fullGraph s)).Nonempty)
    (high : 2^216≤p) (f : (I → ZMod p) → ℝ) : nrm (halfLaw hn) f ≤ (1+1/2^84)*nrm (oldMarginal hn₂) f := by
  let μ := halfLaw hn
  let m := oldMarginal hn₂
  let c : ℝ := 1+1/2^84
  have cpos : 0≤c := by dsimp [c]; norm_num
  have density (x) : μ.weight x ≤ c^2*m.weight x := by
    by_cases hx : x∈injLabellings (ZMod p) (halfGraph s)
    · have ratio := normalized_close (old_row high h3 w hn x hx) (old_normalizer high h3 w hn)
      have k := mul_le_mul_of_nonneg_left ratio.1 (μ.nonneg x)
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

private theorem leading (v : Fin 3) (hp : P3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) (G (isRL v))).Nonempty)
    (f g : (I → ZMod p) → ℝ) (of' : Observable observedSites (fun x=>(f x:ℂ)))
    (og : Observable observedSites (fun x=>(g x:ℂ))) (sk : Bool) :
    let μ := halfLaw hn
    let K := mixtureStars (p:=p) (data v false)
    let F := center μ f
    let G := center μ g
    |signed sk (form μ K F G) (form μ K G F)| ≤ rp p*((cap v false sk:ℝ)-(rebate v sk:ℝ))*nrm μ f*nrm μ g := by
  let μ := halfLaw hn
  let c := fun t : (I → ZMod p) → ℝ => fun x => (t x:ℂ)
  have fc (u : (I → ZMod p) → ℝ) : cent μ.weight (c u)=c (center μ u) := by
    funext x
    simp only [cent,c,muE_ofReal,center,Complex.ofReal_sub]
  have V (u : (I → ZMod p) → ℝ) : Real.sqrt (∑ x,μ.weight x*‖c u x‖^2)=nrm μ u := by
    rw [show (∑ x,μ.weight x*‖c u x‖^2)=μ.expect (fun x=>u x^2) from real_energy μ u,sqrt_energy]
  have eq (K F G) : kernelForm μ μ K F G=form μ K F G := (kernelForm_apply ..).trans (form_nested ..).symm
  obtain ⟨hs,ha⟩ := observed_forms v hn hp h3 w (c f) (c g) of' og
  dsimp only [μ] at fc V eq
  simp only [fc,V] at hs ha
  simp only [symBil,skewBil,c,bil_ofReal,Complex.conj_ofReal,
    ←Complex.ofReal_add,←Complex.ofReal_sub,←Complex.ofReal_ofNat,←Complex.ofReal_div,Complex.norm_real,Real.norm_eq_abs,eq] at hs ha
  cases sk
  · exact hs
  · exact ha

theorem physical_signed (v : Fin 3) (hp : P3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) (G (isRL v))).Nonempty) (hn₂ : (injLabellings (ZMod p) (fullGraph (isRL v))).Nonempty)
    (high : 2^216≤p) (D : ComponentEstimates v hp h3 w hn hn₂)
    (f g : (I → ZMod p) → ℝ) (of' : Observable observedSites (fun x=>(f x:ℂ)))
    (og : Observable observedSites (fun x=>(g x:ℂ))) (sk : Bool) :
    let m := oldMarginal hn₂
    let Q := correctedMixture v hp h3 w hn hn₂ D
    let O := oldPair hn₂
    let Δ := fun f g=>paired Q f g-paired O f g
    |signed sk (Δ f g) (Δ g f)| ≤ rp p*((cap v false sk:ℝ)-(rebate v sk:ℝ)+1/1000)*nrm m f*nrm m g := by
  let μ := halfLaw hn
  let m := oldMarginal hn₂
  let Q := correctedMixture v hp h3 w hn hn₂ D
  let O := oldPair hn₂
  let K := mixtureStars (p:=p) (data v false)
  let P : ℝ := (cap v false sk:ℝ)-(rebate v sk:ℝ)
  let err : ℝ := 1/2048
  have ml : margX Q=m := law_ext (fun x=>(correctedMixture_marginals v hp h3 w hn hn₂ D x).1)
  have mr : margY Q=m := law_ext (fun x=>(correctedMixture_marginals v hp h3 w hn hn₂ D x).2)
  have left (u : (I → ZMod p) → ℝ) : Q.expect (fun z=>u z.1)=O.expect (fun z=>u z.1) :=
    (expect_fst Q u).trans ((congrArg (fun M=>FiniteLaw.expect M u) (ml.trans (oldPair_marginals hn₂).1.symm)).trans (FiniteLaw.expect_map _ _ _))
  have right (u : (I → ZMod p) → ℝ) : Q.expect (fun z=>u z.2)=O.expect (fun z=>u z.2) :=
    (expect_snd Q u).trans ((congrArg (fun M=>FiniteLaw.expect M u) (mr.trans (oldPair_marginals hn₂).2.symm)).trans (FiniteLaw.expect_map _ _ _))
  have rr := (radius_small high).1
  have rem (u v') : |paired Q u v'-paired O u v'-form μ K (center μ u) (center μ v')|≤err*rp p*nrm μ u*nrm μ v' := by
    rw [←centered_pair μ Q O left right u v']
    have k := mixture_star v hp h3 w hn hn₂ high D (center μ u) (center μ v') (expect_center ..) (expect_center ..)
    exact k.trans (mul_le_mul (mul_le_mul_of_nonneg_left (nrm_center_le ..) (mul_nonneg (by norm_num) rr)) (nrm_center_le ..) (nrm_nonneg ..)
      (mul_nonneg (mul_nonneg (by norm_num) rr) (nrm_nonneg ..)))
  have rev := rem g f
  rw [mul_right_comm (err*rp p)] at rev
  have h := signed_error sk (rem f g) rev (leading v hp h3 w hn f g of' og sk)
  let c : ℝ := 1+1/2^84
  have hP : (0:ℝ)≤P ∧ P≤2 := by
    have H : ∀ (a : Fin 3) (sk : Bool), (0:ℚ)≤cap a false sk-rebate a sk ∧ cap a false sk-rebate a sk≤2 := by decide +kernel
    dsimp only [P]
    exact_mod_cast H v sk
  have pr : 0≤rp p*(P+err) := mul_nonneg rr (add_nonneg hP.1 (by norm_num [err]))
  have norm := mul_le_mul (chart_to_old _ h3 w hn hn₂ high f) (chart_to_old _ h3 w hn hn₂ high g)
    (nrm_nonneg ..) (mul_nonneg (by norm_num) (nrm_nonneg ..))
  have coeff : (P+err)*c^2≤P+1/1000 := by dsimp [err,c]; linarith only [hP.2]
  apply h.trans
  change rp p*P*nrm μ f*nrm μ g+err*rp p*nrm μ f*nrm μ g≤rp p*(P+1/1000)*nrm m f*nrm m g
  calc _ = rp p*(P+err)*(nrm μ f*nrm μ g) := by ring
       _ ≤ rp p*(P+err)*(c*nrm m f*(c*nrm m g)) := mul_le_mul_of_nonneg_left norm pr
       _ = rp p*((P+err)*c^2)*nrm m f*nrm m g := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left coeff rr) (nrm_nonneg ..)) (nrm_nonneg ..)

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.High
