module

public import Supplement.PhysicalUpperSoftNineCorrectionEffect

/-! The original and corrected physical pair have the same two marginals.
Consequently the signed change is unchanged on subtracting arbitrary constants
from either half test, including its mean on the reference law. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
open Sarkozy.Extraction Sarkozy.Structured
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.Labellings Sarkozy.F7Repair Sarkozy.PartVLaws Sarkozy.UpperComparison
variable {p : ℕ} [Fact p.Prime] {k : Fin 3}

noncomputable def originalPair (hn₂ : (injLabellings (ZMod p) (G k (Fin 2))).Nonempty) :=
  pairLaw (graphLaw _ hn₂) (fun z => half z 0) (fun z => half z 1)

theorem original_marginals (hn₂ : (injLabellings (ZMod p) (G k (Fin 2))).Nonempty) (x : HalfSpace p k) :
    mX (originalPair hn₂) x=(oldMarginal hn₂).weight x ∧ mY (originalPair hn₂) x=(oldMarginal hn₂).weight x := by
  refine ⟨mX_pairLaw ..,?_⟩
  rw [originalPair,mY_pairLaw]
  have he : (graphLaw _ hn₂).map (fun z => half z 1)=oldMarginal hn₂ := by
    apply law_eq_of_expect
    intro f
    rw [oldMarginal,FiniteLaw.expect_map,FiniteLaw.expect_map]
    have h := graphLaw_expect_comp (G k (Fin 2)) hn₂ (swapLayers k) (swap_graph k) (fun z => f (half z 0))
    have eq (z : V k (Fin 2) → ZMod p) : half (z ∘ swapLayers k) 0=half z 1 := by funext v; simp [half,swapLayers]
    change (graphLaw _ hn₂).expect (fun z => f (half z 1))=(graphLaw _ hn₂).expect (fun z => f (half z 0))
    simpa only [eq] using h
  exact congrArg (fun P => FiniteLaw.weight P x) he

theorem original_chart (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty)
    (hn₂ : (injLabellings (ZMod p) (G k (Fin 2))).Nonempty) (h3 : p%4=3) (f g : (I → ZMod p) → ℝ) :
    chartForm (originalPair hn₂) f g=kernelForm (halfLaw hn) (halfLaw hn) (rawNorm hn (old k)) f g := by
  let μ := halfLaw hn
  unfold chartForm originalPair
  rw [pairLaw_expect]
  have eq := physical_old_expect hn hn₂ h3 (fun x y => f x*g y)
  apply eq.trans
  rw [←kform_frame]
  apply μ.expect_congr
  intro x
  exact μ.expect_congr fun y => by dsimp [kform]; ring

noncomputable abbrev form {X : Type*} [Fintype X] (P : FiniteLaw (X × X)) :=
  pairForm P Prod.fst Prod.snd

theorem form_sub_const {X : Type*} [Fintype X] (P Q : FiniteLaw (X × X))
    (row : ∀ x,mX P x=mX Q x) (col : ∀ x,mY P x=mY Q x) (f g : X → ℝ) (a b : ℝ) :
    form P (fun x => f x-a) (fun x => g x-b)-form Q (fun x => f x-a) (fun x => g x-b)=
      form P f g-form Q f g := by
  have left : margX P=margX Q := law_ext row
  have right : margY P=margY Q := law_ext col
  have eq (ν : FiniteLaw (X × X)) : form ν (fun x => f x-a) (fun x => g x-b)=
      form ν f g-(margX ν).expect f*b-a*(margY ν).expect g+a*b := by
    change ν.expect (fun z => (f z.1-a)*(g z.2-b))=_
    rw [show (fun z : X × X => (f z.1-a)*(g z.2-b))=(fun z => f z.1*g z.2-f z.1*b-a*g z.2+a*b) by funext z;ring]
    simp only [FiniteLaw.expect_add,FiniteLaw.expect_sub,FiniteLaw.expect_mul_const,FiniteLaw.expect_const_mul,
      FiniteLaw.expect_const,expect_fst,expect_snd]
    rfl
  rw [eq,eq,left,right]
  ring

theorem chart_center_change (hp : 2^47≤p) (w : Target.Weil)
    (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (hn₂ : (injLabellings (ZMod p) (G k (Fin 2))).Nonempty)
    (φ : Pat (st k)) {C : ℝ} (P : CorrectedPair (rawPair hn φ w hp) (oldMarginal hn₂) C) (f g : HalfSpace p k → ℝ) :
    let μ := halfLaw hn
    let F := center μ (pull f)
    let G := center μ (pull g)
    chartForm P.pair F G-chartForm (originalPair hn₂) F G=form P.pair f g-form (originalPair hn₂) f g := by
  have h := form_sub_const P.pair (originalPair hn₂)
    (fun x => (P.left x).trans (original_marginals hn₂ x).1.symm)
    (fun x => (P.right x).trans (original_marginals hn₂ x).2.symm) f g ((halfLaw hn).expect (pull f)) ((halfLaw hn).expect (pull g))
  dsimp only
  simpa only [form,pairForm_apply,chartForm,center,pull,Function.comp_apply,Equiv.symm_apply_apply] using h

theorem physical_base_norm_product (hp : 2^47≤p) (h3 : p%4=3) (w : Target.Weil) (h4 : FourCycleBound p)
    (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (hn₂ : (injLabellings (ZMod p) (G k (Fin 2))).Nonempty)
    (φ : Pat (st k)) (hc : upperFate (ordinary (st k) φ)=.changed) (f g : HalfSpace p k → ℝ) :
    let μ := halfLaw hn
    let m := oldMarginal hn₂
    oldFloor p k*(nrm μ (pull f)*nrm μ (pull g))≤nrm m f*nrm m g := by
  intro μ m
  obtain ⟨d,_,bounds⟩ := physical_weight_bounds hp h3 w h4 hn hn₂ φ hc
  have b (v : HalfSpace p k → ℝ) : nrm μ (pull v)≤ Real.sqrt (oldFloor p k)⁻¹*nrm m v :=
    (frame_norm hn v).le.trans
      (dominated_norm (graphLaw _ hn) m d (fun x => (bounds x).1.1) v)
  have both := mul_le_mul (b f) (b g) (nrm_nonneg ..) (mul_nonneg (Real.sqrt_nonneg _) (nrm_nonneg ..))
  have s := Real.sq_sqrt (inv_nonneg.mpr d.le)
  have eq : (Real.sqrt (oldFloor p k)⁻¹*nrm m f)*(Real.sqrt (oldFloor p k)⁻¹*nrm m g)=nrm m f*nrm m g/oldFloor p k := by
    rw [div_eq_mul_inv]
    nlinarith only [congrArg (fun z : ℝ => z*nrm m f*nrm m g) s]
  have h := (le_div_iff₀ d).mp (both.trans_eq eq)
  linarith only [h]

theorem physical_norm_product (hp : 2^47≤p) (h3 : p%4=3) (w : Target.Weil) (h4 : FourCycleBound p)
    (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (hn₂ : (injLabellings (ZMod p) (G k (Fin 2))).Nonempty)
    (φ : Pat (st k)) (hc : upperFate (ordinary (st k) φ)=.changed) (f g : HalfSpace p k → ℝ) :
    let μ := halfLaw hn
    let m := oldMarginal hn₂
    oldFloor p k*(nrm μ (center μ (pull f))*nrm μ (center μ (pull g)))≤nrm m f*nrm m g := by
  intro μ m
  have d := (physical_weight_bounds hp h3 w h4 hn hn₂ φ hc).1
  have h := mul_le_mul (nrm_center_le μ (pull f)) (nrm_center_le μ (pull g)) (nrm_nonneg ..) (nrm_nonneg ..)
  exact (mul_le_mul_of_nonneg_left h d.le).trans (physical_base_norm_product hp h3 w h4 hn hn₂ φ hc f g)

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
