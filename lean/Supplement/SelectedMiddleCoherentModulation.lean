module

public import Supplement.SelectedMiddleCoherentPinVerified
public import Supplement.SelectedMiddleL20MixedPinSwap

/-! A trace multiplies a kernel by a mean of bounded left and right
multipliers sharing the same auxiliary field label. The bounds below
apply to each of the nine terms in the chamber rectangle expansion. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.Labellings
open Sarkozy.PartV.CoherentDictionary Sarkozy.PositiveRoots.CoherentFrame Sarkozy.SpectralD
open Sarkozy.SpectralC.TwoLabel (fieldLaw)
open Protected.PrivatePin (fullLaw)

section Abstract
variable {X Z : Type*} [Fintype X] [Fintype Z]

theorem modulation_form (μ : FiniteLaw X) (π : FiniteLaw Z) (K : X→X→ℝ) (u v : X→Z→ℝ)
    (f g : X→ℝ) :
    kernelForm μ μ (fun x y => K x y*ip π (u x) (v y)) f g =
      π.expect (fun z => kernelForm μ μ K (fun x => u x z*f x) (fun y => v y z*g y)) := by
  simp only [kernelForm_apply,ip]
  rw [Cuts.expect_comm π μ]
  apply μ.expect_congr; intro x
  simp_rw [←μ.expect_const_mul]; rw [Cuts.expect_comm π μ]
  apply μ.expect_congr; intro y
  rw [←FiniteLaw.expect_const_mul,←FiniteLaw.expect_mul_const,←FiniteLaw.expect_const_mul]
  exact π.expect_congr (fun z => by ring)

theorem modulation_bound (μ : FiniteLaw X) (π : FiniteLaw Z) (K : X→X→ℝ) (u v : X→Z→ℝ)
    (hu : ∀ x z, |u x z| ≤ 1) (hv : ∀ y z, |v y z| ≤ 1) {c : ℝ} (hc : 0≤c)
    (hK : ∀ f g, |kernelForm μ μ K f g| ≤ c*nrm μ f*nrm μ g) (f g : X→ℝ) :
    |kernelForm μ μ (fun x y => K x y*ip π (u x) (v y)) f g| ≤ c*nrm μ f*nrm μ g := by
  rw [modulation_form]; apply (π.abs_expect_le _).trans; apply π.expect_le_const; intro z
  apply (hK _ _).trans
  have A := nrm_mul_le μ (fun x => u x z) f zero_le_one (fun x => hu x z)
  have B := nrm_mul_le μ (fun y => v y z) g zero_le_one (fun y => hv y z)
  rw [one_mul] at A B
  exact mul_le_mul (mul_le_mul_of_nonneg_left A hc) B (nrm_nonneg _ _) (mul_nonneg hc (nrm_nonneg _ _))
end Abstract

variable {p : ℕ} [Fact p.Prime]
noncomputable def feature (s : Bool) (S : Support) (x : Full p) (z : ZMod p) :=
  StarMatrix.psi (coreSupport s S) z x.1.val * StarMatrix.psi (privateSupport s S) z ![x.2.val.1,x.2.val.2]

theorem feature_abs (s : Bool) (S : Support) (x : Full p) (z : ZMod p) : |feature s S x z| ≤ 1 := by
  rw [feature,abs_mul]
  exact (mul_le_mul (abs_prod_chiRe_le _ _ _) (abs_prod_chiRe_le _ _ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

noncomputable def swap (A B : CoreT (ZMod p)→PairT (ZMod p)→ℝ) (x y : Full p) := A x.1 y.2*B y.1 x.2
noncomputable def traceTerm (K : Full p→Full p→ℝ) (S : Support) (x y : Full p) := Real.sqrt p*(K x y*chamberTrace S x y)
noncomputable def scoreTerm (K : Full p→Full p→ℝ) (x y : Full p) := K x y*H x y

theorem trace_bound (μ : FiniteLaw (Full p)) (K : Full p→Full p→ℝ) {c : ℝ} (hc : 0≤c)
    (hK : ∀ f g, |kernelForm μ μ K f g| ≤ c*nrm μ f*nrm μ g) (S : Support) (f g : Full p→ℝ) :
    |kernelForm μ μ (traceTerm K S) f g| ≤ (Real.sqrt p*c)*nrm μ f*nrm μ g := by
  unfold traceTerm
  rw [kernelForm_smul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  have h := modulation_bound μ (fieldLaw p) K (feature true S) (feature false S)
    (feature_abs true S) (feature_abs false S) hc hK f g
  simp_rw [chamberTrace_core]; exact (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans_eq (by ring)

theorem score_form (μ : FiniteLaw (Full p)) (K : Full p→Full p→ℝ) (f g : Full p→ℝ) :
    kernelForm μ μ (scoreTerm K) f g = dictionaryEval dictionary39 (fun S => kernelForm μ μ (traceTerm K S) f g) := by
  have e : scoreTerm K=fun x y => (dictionary39.map fun sc => (sc.2:ℝ)*traceTerm K sc.1 x y).sum := by
    funext x y
    change K x y*(Real.sqrt p*(dictionary39.map fun sc => (sc.2:ℝ)*chamberTrace sc.1 x y).sum)=_
    rw [←mul_assoc,←List.sum_map_mul_left]
    apply congrArg List.sum; apply List.map_congr_left; intro sc _; unfold traceTerm; ring
  rw [e,kernelForm_list,dictionaryEval]; simp_rw [kernelForm_smul]

theorem score_price (μ : FiniteLaw (Full p)) (K : Full p→Full p→ℝ) (C : Support→ℝ) (f g : Full p→ℝ) {a : ℝ}
    (h : ∀ sc∈dictionary39, |kernelForm μ μ (traceTerm K sc.1) f g| ≤ C sc.1*a) :
    |kernelForm μ μ (scoreTerm K) f g| ≤ (dictionary39.map (fun sc => |(sc.2:ℝ)| * C sc.1)).sum*a := by
  rw [score_form,←List.sum_map_mul_right]
  apply (abs_dictionaryEval_le ..).trans
  apply List.sum_le_sum; intro sc hs
  apply (mul_le_mul_of_nonneg_left (h sc hs) (abs_nonneg _)).trans_eq; ring

theorem score_bound (μ : FiniteLaw (Full p)) (K : Full p→Full p→ℝ) {c : ℝ} (hc : 0≤c)
    (hK : ∀ f g, |kernelForm μ μ K f g| ≤ c*nrm μ f*nrm μ g) (f g : Full p→ℝ) :
    |kernelForm μ μ (scoreTerm K) f g| ≤ ((13/5)*Real.sqrt p*c)*nrm μ f*nrm μ g := by
  have b := score_price μ K (fun _ => (1:ℝ)) f g (a:=(Real.sqrt p*c)*nrm μ f*nrm μ g)
    (fun sc _ => by rw [one_mul]; exact trace_bound μ K hc hK sc.1 f g)
  have sum : (dictionary39.map (fun sc => |(sc.2:ℝ)|)).sum=13/5 := by
    have h := congrArg (fun a : ℚ => (a:ℝ)) dictionary39_abs_sum
    simpa only [Rat.cast_list_sum,List.map_map,Function.comp_def,Rat.cast_abs,Rat.cast_div,Rat.cast_ofNat] using h
  simp only [mul_one,sum] at b
  exact b.trans_eq (by ring)

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion
