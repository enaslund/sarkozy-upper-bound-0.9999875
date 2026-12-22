module

public import Sarkozy.Cuts.Projection
public import Sarkozy.Cuts.Tilt

/-! A kernel observed on independent source and target coordinates pays half
its centered form bound in each of its symmetric and skew parts (§26). -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Strict.Projection
open Sarkozy.Cuts Sarkozy.Recentering Sarkozy.Peyre
variable {Ω A B : Type} [Fintype Ω] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
private theorem energy (μ : FiniteLaw Ω) (L : Ω → A) (R : Ω → B)
    (hi : ∀ (u : A → ℝ) (v : B → ℝ), μ.expect (fun x => u (L x)*v (R x))=
      μ.expect (u ∘ L)*μ.expect (v ∘ R)) (f : Ω → ℝ) (hf : μ.expect f=0) :
    nrm μ (condExp μ L f)^2+nrm μ (condExp μ R f)^2 ≤ nrm μ f^2 := by
  let l := condExp μ L f
  let r := condExp μ R f
  obtain ⟨u,hu⟩ := exists_fun_of_isFunOf L l (condExp_isFunOf μ L f)
  obtain ⟨v,hv⟩ := exists_fun_of_isFunOf R r (condExp_isFunOf μ R f)
  have hl : l=u ∘ L := funext hu
  have hr : r=v ∘ R := funext hv
  have h₁ : ip μ l r=0 := by
    change μ.expect (fun x => l x*r x)=0
    rw [hl,hr]
    change μ.expect (fun x => u (L x)*v (R x))=0
    rw [hi,←hl,show μ.expect l=0 from (expect_condExp μ L f).trans hf,zero_mul]
  have h₂ : ip μ l l=ip μ f l := expect_condExp_mul μ L f l (condExp_isFunOf μ L f)
  have h₃ : ip μ r r=ip μ f r := expect_condExp_mul μ R f r (condExp_isFunOf μ R f)
  have hs : 0 ≤ ip μ (fun x => f x-l x-r x) (fun x => f x-l x-r x) :=
    (sq_nonneg _).trans_eq (nrm_sq_eq μ _)
  have eq : ip μ (fun x => f x-l x-r x) (fun x => f x-l x-r x)=
      ip μ f f+ip μ l l+ip μ r r-2*ip μ f l-2*ip μ f r+2*ip μ l r := by
    unfold ip FiniteLaw.expect
    simp only [←Finset.sum_add_distrib,←Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _; ring
  rw [eq,h₁,←h₂,←h₃] at hs
  rw [nrm_sq_eq,nrm_sq_eq,nrm_sq_eq]
  change ip μ l l + ip μ r r ≤ ip μ f f
  linarith

private theorem cross {a b c d s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : a^2+b^2 ≤ s^2) (k : c^2+d^2 ≤ t^2) : a*d+b*c ≤ s*t := by
  apply le_of_sq_le_sq _ (mul_nonneg hs ht)
  have hh := mul_le_mul h k (by positivity : 0 ≤ c^2+d^2) (sq_nonneg s)
  nlinarith only [hh,sq_nonneg (a*c-b*d)]

/-- The factor 1/2 is exact for two independent readings of the same
reference law. It applies to arbitrary centered tests in the full space. -/
theorem half (μ : FiniteLaw Ω) (L : Ω → A) (R : Ω → B)
    (hi : ∀ (u : A → ℝ) (v : B → ℝ), μ.expect (fun x => u (L x)*v (R x))=
      μ.expect (u ∘ L)*μ.expect (v ∘ R)) (K : A → B → ℝ) {C : ℝ} (hc : 0≤C)
    (bound : ∀ f g, (μ.map L).expect f=0 → (μ.map R).expect g=0 →
      |kernelForm (μ.map L) (μ.map R) K f g| ≤ C*nrm (μ.map L) f*nrm (μ.map R) g)
    (f g : Ω → ℝ) (hf : μ.expect f=0) (hg : μ.expect g=0) :
    let T := kernelForm μ μ (fun x y => K (L x) (R y))
    |(T f g+T g f)/2| ≤ C/2*nrm μ f*nrm μ g ∧ |(T f g-T g f)/2| ≤ C/2*nrm μ f*nrm μ g := by
  intro T
  have side (a b : Ω → ℝ) (ha : μ.expect a=0) (hb : μ.expect b=0) :
      |T a b| ≤ C*nrm μ (condExp μ L a)*nrm μ (condExp μ R b) := by
    obtain ⟨u,hu⟩ := exists_fun_of_isFunOf L (condExp μ L a) (condExp_isFunOf μ L a)
    obtain ⟨v,hv⟩ := exists_fun_of_isFunOf R (condExp μ R b) (condExp_isFunOf μ R b)
    have h₁ : condExp μ L a=fun x => u (L x) := funext hu
    have h₂ : condExp μ R b=fun x => v (R x) := funext hv
    have hu₀ : (μ.map L).expect u=0 := by rw [FiniteLaw.expect_map,Function.comp_def,←h₁,expect_condExp,ha]
    have hv₀ : (μ.map R).expect v=0 := by rw [FiniteLaw.expect_map,Function.comp_def,←h₂,expect_condExp,hb]
    have h := bound u v hu₀ hv₀
    rwa [kernelForm_map,nrm_map,nrm_map,←h₁,←h₂,←kernelForm_condExp] at h
  have h := mul_le_mul_of_nonneg_left (cross (nrm_nonneg μ f) (nrm_nonneg μ g)
    (energy μ L R hi f hf) (energy μ L R hi g hg)) hc
  have h' : |T f g| + |T g f| ≤ C*(nrm μ f*nrm μ g) := by
    linarith only [side f g hf hg,side g f hg hf,h]
  constructor
  · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [abs_add_le (T f g) (T g f),h']
  · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [abs_sub (T f g) (T g f),h']

end Sarkozy.RecordInduction.UpperRepair.Nine.Strict.Projection
