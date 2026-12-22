module

public import Supplement.PhysicalSelectedMiddleMatchingTwoNorm
public import Sarkozy.OpsCore.LeadBlock

/-! Aggregate the sharp matching remainder over all physical prime supports.
The leading form is exactly the existing orthogonal singleton `singForm`. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.MatchingStar
open Finset Matrix Sarkozy.IndexSupport Sarkozy.Mixing Sarkozy.NormBoundsPaper2 Sarkozy.SignedGram Sarkozy.OpsCore
open scoped BigOperators

variable {K : Type} [Fintype K] [DecidableEq K] {X : K→Type} [∀k,Fintype (X k)] [∀k,DecidableEq (X k)]

theorem tensor_skew_star {m : ∀k,X k→ℝ} (hm : ∀k x,0 ≤ m k x) (hm1 : ∀k,∑x,m k x=1)
    {P : ∀k,Matrix (X k) (X k) ℝ} (hP : IsCoupling m P) (hpos : ∀k x y,0 ≤ P k x y)
    {ρ σ e : ℝ} (hr : 0 ≤ ρ) (hr1 : ρ ≤ 1) (hsig : 0 ≤ σ) (hρ : ∀k,CentredNorm (m k) (P k) ρ)
    (hsym : ∀k,CentredNorm (m k) (symM (P k)) σ) (he : 0 ≤ e) (h2 : 2*(ρ*σ) ≤ e) (h3 : ρ^3 ≤ e)
    (Λ : ∀k,(X k→ℝ)→(X k→ℝ)→ℝ) (hΛ : ∀k,Λ k 0 0=0)
    (hsingle : ∀k (u v : X k→ℝ),∑a,m k a*u a=0 → ∑a,m k a*v a=0 →
      |chg1 (P k) (P k) (1/2) (-1/2) 0 u v-Λ k u v| ≤ e*Real.sqrt (∑a,m k a*u a^2)*Real.sqrt (∑a,m k a*v a^2))
    (x₀ : ∀ k,X k) (φ ψ : (∀k,X k)→ℝ) :
    |chg P P (1/2) (-1/2) 0 φ ψ-singForm m x₀ Λ φ ψ| ≤ e*Real.sqrt (ip m φ φ)*Real.sqrt (ip m ψ ψ) := by
  refine bilin_le_of_sectors hm hm1 (fun f g=>chg P P (1/2) (-1/2) 0 f g-singForm m x₀ Λ f g) (fun f g=>?_) he (fun l φ ψ=>?_) φ ψ
  · simp only [chg,dot_decomp hm1 (fun l=>SP_comm hP l) f g,dot_decomp hm1 (fun l=>SP_comm hP l) g f,
      singForm_decomp hm1 x₀ Λ hΛ f g,mul_sum,sum_add_distrib,sum_sub_distrib]
  set S := univ.filter fun j=>l j=true
  set f := SP m l*ᵥ φ
  set g := SP m l*ᵥ ψ
  have hf0 := ip_nonneg hm f
  have hg0 := ip_nonneg hm g
  rcases Nat.lt_or_ge S.card 2 with hS | hS
  · rcases Nat.lt_or_ge S.card 1 with hS0 | hS1
    · have hSe : S=∅ := card_eq_zero.mp (by omega)
      have hlne j : l≠sing j := by
        intro eq
        have hss : S={j} := by change univ.filter (fun k=>l k=true)=_;rw [eq,sing_filter]
        rw [hSe] at hss
        simp only [empty_ne_singleton] at hss
      have ef : f=fun _=>f x₀ := SP_empty_eq l hSe x₀ φ
      have eg : g=fun _=>g x₀ := SP_empty_eq l hSe x₀ ψ
      have hz : chg P P (1/2) (-1/2) 0 f g=0 := by
        unfold chg
        rw [ef,eg,dot_piKron_const hP hm1,dot_piKron_const hP hm1]
        ring
      rw [hz,singForm_SP_of_ne hm1 x₀ Λ hΛ l hlne φ ψ,sub_zero,abs_zero]
      exact mul_nonneg (mul_nonneg he (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    · -- a singleton sector
      obtain ⟨i, hi⟩ := card_eq_one.mp (show S.card = 1 by omega)
      have hl : l ≠ fun _ => false := by
        intro h
        have : i ∈ S := by rw [hi]; exact mem_singleton_self i
        simp [S, h] at this
      set u := fun a => f (Function.update x₀ i a)
      set v := fun a => g (Function.update x₀ i a)
      have ef : f = fun x => u (x i) := SP_single_eq l hi x₀ φ
      have eg : g = fun x => v (x i) := SP_single_eq l hi x₀ ψ
      have hu : ∑ a, m i a * u a = 0 := by
        have h := ip_one_SP hm1 hl φ
        change ip m (fun _ => 1) f = 0 at h
        rw [ef, show (fun _ : ∀ j, X j => (1 : ℝ)) = fun x => (fun _ : X i => (1 : ℝ)) (x i)
          from rfl, ip_single hm1 i (fun _ => (1 : ℝ)) u] at h
        simpa using h
      have hv : ∑ a, m i a * v a = 0 := by
        have h := ip_one_SP hm1 hl ψ
        change ip m (fun _ => 1) g = 0 at h
        rw [eg, show (fun _ : ∀ j, X j => (1 : ℝ)) = fun x => (fun _ : X i => (1 : ℝ)) (x i)
          from rfl, ip_single hm1 i (fun _ => (1 : ℝ)) v] at h
        simpa using h
      have h1 := hsingle i u v hu hv
      have hc : chg P P (1/2) (-1/2) 0 f g = chg1 (P i) (P i) (1/2) (-1/2) 0 u v := by
        unfold chg chg1
        rw [ef, eg, dot_piKron_single hP hm1, dot_piKron_single hP hm1]
      have hnu : ip m f f = ∑ a, m i a * u a ^ 2 := by
        rw [ef, ip_single hm1]
        exact sum_congr rfl fun a _ => by ring
      have hnv : ip m g g = ∑ a, m i a * v a ^ 2 := by
        rw [eg, ip_single hm1]
        exact sum_congr rfl fun a _ => by ring
      have hLi : singForm m x₀ Λ f g=Λ i u v := by
        change singForm m x₀ Λ (SP m l*ᵥ φ) (SP m l*ᵥ ψ)=_
        have hli := sing_of_card_one hi
        rw [hli,singForm_SP_sing hm1 x₀ Λ hΛ i φ ψ]
        simp only [u,v,f,g,hli]
      rw [hc,hLi,hnu,hnv]
      exact h1
  · have hlne k : l≠sing k := by
      intro eq
      have hk : S={k} := by change univ.filter (fun k=>l k=true)=_;rw [eq,sing_filter]
      rw [hk,card_singleton] at hS
      omega
    rw [singForm_SP_of_ne hm1 x₀ Λ hΛ l hlne φ ψ,sub_zero]
    by_cases hS2 : S.card=2
    · obtain ⟨i,j,hij,hijS⟩ := card_eq_two.mp hS2
      exact (two_sector_skew hm hm1 hP hpos hr hsig hρ hsym l i j hij hijS φ ψ).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    · have hsc : 3 ≤ S.card := by omega
      have hc : (∏ _k∈S,ρ) ≤ e := by rw [prod_const];exact (pow_le_pow_of_le_one hr hr1 hsc).trans h3
      have hcn : 0 ≤ ∏_k∈S,ρ := prod_nonneg fun _ _=>hr
      have hα := abs_le_of_sq_le' hf0 hcn (sector_dot_sq_le hm hm1 hP hpos (fun _=>ρ) hρ l f ψ)
      have hβ := abs_le_of_sq_le' hg0 hcn (sector_dot_sq_le hm hm1 hP hpos (fun _=>ρ) hρ l g φ)
      have h1 := hα.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
      have h2 := hβ.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
      change |_| ≤ e*Real.sqrt (ip m f f)*Real.sqrt (ip m g g) at h1
      change |_| ≤ e*Real.sqrt (ip m g g)*Real.sqrt (ip m f f) at h2
      change |chg P P (1/2) (-1/2) 0 f g| ≤ e*Real.sqrt (ip m f f)*Real.sqrt (ip m g g)
      rw [chg,abs_le]
      rw [abs_le] at h1 h2
      constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2]

end Sarkozy.RecordInduction.Selected.Repair.MatchingStar
