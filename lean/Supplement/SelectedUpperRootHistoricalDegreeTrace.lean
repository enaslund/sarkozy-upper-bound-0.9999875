module

public import Supplement.SelectedUpperRootHistoricalDegreeGram

/-! A real affine-covariant error kernel has scalar Gram on the mean-zero
characters at a prime congruent to three modulo four. Its one-mode error is
therefore bounded by its physical trace divided by `p-1`. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.DegreeTrace
open Finset Sarkozy.SpectralC Sarkozy.SpectralD
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [Fact p.Prime] {Y J : Type*} [Fintype Y] [Fintype J]

noncomputable def mode (K : J → Y → ZMod p → ℝ) (w : J → ℂ) (x : Y) : ℂ :=
  ∑ j,w j*kerMap (K j) (ech (1 : ZMod p)) x

noncomputable def trace (μ : Y → ℝ) (K : J → Y → ZMod p → ℝ) : ℝ :=
  ∑ j,∑ x,μ x*((p:ℝ)*∑ a,(K j x a)^2)

omit [Fintype Y] in
private theorem intertwines {μ : Y → ℝ} (G : AffAction p Y μ) (K : Y → ZMod p → ℝ)
    (hK : ∀ (s c : ZMod p), s≠0 → IsSquare s → ∀ y a,K (G.act s c y) (s*a+c)=K y a)
    (s c : ZMod p) (hs : s≠0) (hsq : IsSquare s) (h : ZMod p→ℂ) (y : Y) :
    kerMap K (fun a=>h (s*a+c)) y=kerMap K h (G.act s c y) := by
  have hb : Function.Bijective (fun a : ZMod p=>s*a+c) := by
    constructor
    · intro a b e; exact mul_left_cancel₀ hs (add_right_cancel e)
    · intro a; refine ⟨s⁻¹*(a-c),?_⟩; field_simp; ring
  unfold kerMap
  rw [← hb.sum_comp (fun a=>(K (G.act s c y) a:ℂ)*h a)]
  simp only [hK s c hs hsq]

private theorem column (hp3 : p%4=3) (μ : Y → ℝ) (hμ : ∀y,0≤μ y) (G : AffAction p Y μ) (K : Y → ZMod p → ℝ)
    (hK : ∀ (s c : ZMod p), s≠0 → IsSquare s → ∀ y a,K (G.act s c y) (s*a+c)=K y a) :
    ((p:ℝ)-1)*(∑ x,μ x*‖kerMap K (ech (1:ZMod p)) x‖^2) ≤ ∑ x,μ x*((p:ℝ)*∑ a,(K x a)^2) := by
  obtain ⟨α,hα,htr⟩ := intertwiner_gram_self (by omega) hp3 G K (intertwines G K hK)
  have hm : meanC (ech (1:ZMod p))=0 := by rw [meanC_ech,ite_eq_right one_ne_zero]
  have hx := norm_kerMap_sq μ K (ech (1:ZMod p))
  rw [show gramOp μ K K (ech (1:ZMod p))=fun a=>(α:ℂ)*ech 1 a from funext (hα _ hm),ip_ech_smul] at hx
  have he : ∑ x,μ x*‖kerMap K (ech (1:ZMod p)) x‖^2=α := by exact_mod_cast hx
  rw [he,trace_gramOp] at *
  have htr' : (p-1:ℝ)*α=∑ x,μ x*((p:ℝ)*∑ a,(K x a)^2-(∑ a,K x a)^2) := by
    apply Complex.ofReal_injective
    push_cast
    rw [←htr]
    simp only [pow_two]
  rw [htr']
  apply sum_le_sum
  intro x _
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (hμ x)

theorem bound (hp3 : p%4=3) (μ : Y → ℝ) (hμ : ∀y,0≤μ y) (G : AffAction p Y μ)
    (K : J → Y → ZMod p → ℝ) (hK : ∀j (s c : ZMod p),s≠0 → IsSquare s → ∀y a,K j (G.act s c y) (s*a+c)=K j y a)
    (w : J→ℂ) : ∑ x,μ x*‖mode K w x‖^2 ≤ trace μ K/((p:ℝ)-1)*Spectral.sqn w := by
  have hd : 0<(p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hrows : (∑ j,∑ x,μ x*‖kerMap (K j) (ech (1:ZMod p)) x‖^2) ≤ trace μ K/((p:ℝ)-1) := by
    rw [le_div_iff₀ hd,mul_comm,mul_sum]
    exact sum_le_sum fun j _=>column hp3 μ hμ G (K j) (hK j)
  calc _ ≤ ∑ x, μ x*(Spectral.sqn w* ∑ j,‖kerMap (K j) (ech (1:ZMod p)) x‖^2) := by
          apply sum_le_sum
          intro x _
          apply mul_le_mul_of_nonneg_left _ (hμ x)
          have hk := (norm_sum_le univ (fun j=>w j*kerMap (K j) (ech (1:ZMod p)) x))
          simp only [norm_mul] at hk
          exact (pow_le_pow_left₀ (norm_nonneg _) hk 2).trans (sum_mul_sq_le_sq_mul_sq univ _ _)
       _ = (∑ j,∑ x,μ x*‖kerMap (K j) (ech (1:ZMod p)) x‖^2)*Spectral.sqn w := by
          rw [sum_comm (f:=fun j x=>μ x*‖kerMap (K j) (ech (1:ZMod p)) x‖^2),sum_mul]
          apply sum_congr rfl
          intro x _
          rw [←mul_sum]; ring
       _ ≤ _ := mul_le_mul_of_nonneg_right hrows (Spectral.sqn_nonneg w)

end Sarkozy.RecordInduction.UpperPrime.RootFrame.DegreeTrace
