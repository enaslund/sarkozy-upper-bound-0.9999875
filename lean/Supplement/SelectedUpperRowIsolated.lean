module

public import Supplement.SelectedUpperRowMatching

/-! Middle-row density when all graph edges join the two outer rows.
Translating those rows together loses at most two ordered pairs of
coordinates per pair of positions in the pinned and outer rows. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.IsolatedRow

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.BlockRows Sarkozy.TailCorr Sarkozy.FiveType

variable {Q : Type} [Fintype Q] [DecidableEq Q] {p : ℕ} [Fact p.Prime]
local notation "V" => Q → ZMod p

def shifts (z : V × V) (b : V) : Finset (ZMod p) :=
  univ.image (fun u : (Fin 2 × Q) × Q => b u.2 - ![z.1,z.2] u.1.1 u.1.2)

omit [DecidableEq Q] in
private theorem card_shifts (z : V × V) (b : V) :
    (shifts z b).card ≤ 2*Fintype.card Q^2 := by
  refine card_image_le.trans ?_
  simp [Fintype.card_prod,pow_two,Nat.mul_assoc]

def translate (t : ZMod p) : (V × V) ≃ (V × V) where
  toFun z := (fun q => z.1 q+t,fun q => z.2 q+t)
  invFun z := (fun q => z.1 q-t,fun q => z.2 q-t)
  left_inv z := by simp
  right_inv z := by simp

private theorem mass (F : FiniteLaw (Fin 3 → V)) (b : V) :
    ∑ z : V × V, F.weight ![z.1,b,z.2] = (nuOf F).weight b := by
  rw [Fintype.sum_prod_type]
  exact sum_sum_weight_mid F b

/-- Compare the weights of two middle rows by translating each completion.
The common number of possible translates for the two outer rows is p. -/
theorem translate_bound (F : FiniteLaw (Fin 3 → V)) (b b' : V)
    (h : ∀ (z : V × V) (t : ZMod p), t ∉ shifts z b' →
      F.weight ![z.1,b,z.2] ≤ F.weight ![(translate t z).1,b',(translate t z).2]) :
    ((p:ℝ)-(2*Fintype.card Q^2:ℕ))* (nuOf F).weight b ≤ (p:ℝ)*(nuOf F).weight b' := by
  classical
  let a (z : V × V) := F.weight ![z.1,b,z.2]
  let a' (z : V × V) := F.weight ![z.1,b',z.2]
  let d : ℕ := 2*Fintype.card Q^2
  have hz (z : V × V) : (p:ℝ)*a z ≤ (∑ t : ZMod p, a' (translate t z)) + (d:ℝ)*a z := by
    have g (t : ZMod p) : a z ≤ a' (translate t z) + if t ∈ shifts z b' then a z else 0 := by
      split_ifs with ht
      · exact le_add_of_nonneg_left (F.nonneg _)
      · simpa only [add_zero] using h z t ht
    have hh := sum_le_sum (fun t (_ : t ∈ univ) => g t)
    simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,sum_add_distrib,sum_ite_mem,
      univ_inter] at hh
    exact hh.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
      (by exact_mod_cast card_shifts z b' : ((shifts z b').card:ℝ) ≤ d) (F.nonneg _)))
  have hh := sum_le_sum (fun z (_ : z ∈ univ) => hz z)
  simp only [sum_add_distrib,← mul_sum] at hh
  have he : (∑ z : V × V, ∑ t : ZMod p, a' (translate t z)) = (p:ℝ)*(nuOf F).weight b' := by
    rw [sum_comm]
    simp_rw [(translate _).sum_comp a']
    rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mass F b']
  rw [he,show ∑ z, a z = (nuOf F).weight b from mass F b] at hh
  dsimp only [d] at hh
  linarith only [hh]

/-- A common completion bound and an exactly uniform matching middle marginal
give the two-sided logarithmic estimate required by the joint record. -/
theorem middle_price (E F : FiniteLaw (Fin 3 → V)) {c ell : ℝ}
    (hE : ∀ w, E.weight w = if JInj w then c else 0)
    (hs : GamSupported E F)
    (hF : ∀ b, (nuOf F).weight b ≠ 0 → Function.Injective b)
    (ht : ∀ b b', Function.Injective b' → ∀ (z : V × V) (t : ZMod p), t ∉ shifts z b' →
      F.weight ![z.1,b,z.2] ≤ F.weight ![(translate t z).1,b',(translate t z).2])
    (hp : 4*Fintype.card Q^2 ≤ p) (hprice : 4*(Fintype.card Q:ℝ)^2 ≤ (p:ℝ)*ell)
    (b : V) (hb : (nuOf E).weight b ≠ 0) :
    Real.exp (-ell) ≤ midDens E F b ∧ midDens E F b ≤ Real.exp ell := by
  classical
  let d : ℕ := 2*Fintype.card Q^2
  let S := univ.filter (fun v : V => Function.Injective v)
  have hinj := inj_of_nu E hE hb
  have hbS : b ∈ S := mem_filter.mpr ⟨mem_univ _,hinj⟩
  have hcount : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr ⟨b,hbS⟩
  have hpp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hd : 2*(d:ℝ) ≤ p := by dsimp [d]; push_cast; exact_mod_cast (by omega : 2*(2*Fintype.card Q^2) ≤ p)
  have hdp : 0 < (p:ℝ)-d := by linarith
  have hprice' : 2*(d:ℝ) ≤ (p:ℝ)*ell := by dsimp [d]; push_cast; linarith
  have hn : 0 ≤ ell := nonneg_of_mul_nonneg_right ((mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg d)).trans hprice') hpp
  have hh : (p:ℝ) ≤ ((p:ℝ)-d)*Real.exp ell := calc
    _ ≤ ((p:ℝ)-d)*(1+ell) := by
      nlinarith only [hprice',mul_nonneg (sub_nonneg.mpr hd) hn]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ell]) hdp.le
  have ratio (v w : V) (hw : Function.Injective w) : (nuOf F).weight v ≤ Real.exp ell*(nuOf F).weight w := by
    apply (mul_le_mul_iff_right₀ hdp).mp
    exact (translate_bound F v w (ht v w hw)).trans ((mul_le_mul_of_nonneg_right hh ((nuOf F).nonneg w)).trans_eq (by ring))
  have offE (v : V) (hv : v ∉ S) : (nuOf E).weight v = 0 := by
    rw [nu_eq E hE,ite_eq_right (fun hi => hv (mem_filter.mpr ⟨mem_univ _,hi⟩))]
  have offF (v : V) (hv : v ∉ S) : (nuOf F).weight v = 0 := by
    by_contra h0
    exact hv (mem_filter.mpr ⟨mem_univ _,hF v h0⟩)
  have hnorm : (nuOf E).weight b*(S.card:ℝ) = 1 := by
    calc _ = ∑ _v ∈ S, (nuOf E).weight b := by rw [sum_const,nsmul_eq_mul,mul_comm]
         _ = ∑ v ∈ S, (nuOf E).weight v := sum_congr rfl fun v hv => by
           rw [nu_eq E hE,nu_eq E hE,ite_eq_left hinj,ite_eq_left (mem_filter.mp hv).2]
         _ = 1 := (sum_subset (subset_univ S) (fun v _ hv => offE v hv)).trans (nuOf E).total
  have en := lt_of_le_of_ne ((nuOf E).nonneg b) hb.symm
  rw [midDens_eq_ratio E F hs hb,Real.exp_neg,le_div_iff₀ en,div_le_iff₀ en]
  constructor
  · have lo := one_le_mul_weight_mul_card (nuOf F) S b offF (fun v _ => ratio v b hinj)
    rw [←hnorm] at lo
    have hh' := (mul_le_mul_iff_left₀ hcount).mp lo
    calc _ ≤ (Real.exp ell)⁻¹*(Real.exp ell*(nuOf F).weight b) := mul_le_mul_of_nonneg_left hh' (by positivity)
         _ = _ := inv_mul_cancel_left₀ (Real.exp_ne_zero _) _
  · have hi := weight_mul_card_le (nuOf F) S b offF (fun v hv => ratio b v (mem_filter.mp hv).2)
    apply (mul_le_mul_iff_left₀ hcount).mp
    rwa [mul_assoc,hnorm,mul_one]

end Sarkozy.RecordInduction.UpperPrime.IsolatedRow
