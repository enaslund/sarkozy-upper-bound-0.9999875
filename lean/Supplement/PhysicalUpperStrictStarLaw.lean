module

public import Supplement.PhysicalUpperStrictEmbedding
public import Supplement.PhysicalUpperStrictPrices

/-! The SS star on the physical nine-label injective law. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Strict.Star

open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.FiveType.Blocks Sarkozy.PartVLaws

def pack {p : ℕ} (x : Half (ZMod p)) (a : Fin 3) (b : Idx) : ZMod p := x (a,b.1)

private def packing (p : ℕ) : Half (ZMod p) ↪ (Fin 3 → Triple p) where
  toFun := pack
  inj' := by
    intro x y h
    ext v
    exact congrFun (congrFun h v.1) (v.2,0)

private theorem triple_card (p : ℕ) [Fact p.Prime] : Fintype.card (Triple p)=p^3 := by
  rw [Fintype.card_fun,ZMod.card,show Fintype.card Idx=3 by decide]

private theorem cube_card (p : ℕ) [Fact p.Prime] : Fintype.card (Fin 3 → Triple p)=p^9 := by
  rw [Fintype.card_fun,Fintype.card_fin,triple_card,←pow_mul]

private theorem cube_uniform (p : ℕ) [Fact p.Prime] : cube p=FiniteLaw.uniform _ := by
  apply law_ext
  intro x
  simp [cube,triple,blockLaw,FiniteLaw.uniform,show Fintype.card Idx=3 by decide,ZMod.card,
    ←pow_mul]

/-- The loss in restricting nine independent field coordinates to an injective
labelling is at most 1+88/p throughout the finite upper range. -/
theorem restriction_loss (p : ℕ) [Fact p.Prime] [Nonempty (Half (ZMod p))] (hp : 400≤p) :
    (Fintype.card (Fin 3 → Triple p):ℝ)/Fintype.card (Half (ZMod p)) ≤ 1+88/(p:ℝ) := by
  let H := Fintype.card (Half (ZMod p))
  have h₁ : 0<(H:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h : (400:ℝ)≤p := by exact_mod_cast hp
  have hp₀ : 0<(p:ℝ) := by linarith
  have hc : (p:ℝ)^9*(1-72/(p:ℝ)) ≤ (p-8:ℝ)^9 := by
    have hb := one_add_mul_le_pow (a:=-8/(p:ℝ)) (by rw [le_div_iff₀ hp₀]; linarith) 9
    have he : 1+ -8/(p:ℝ)=((p:ℝ)-8)/p := by field_simp; ring
    rw [he,div_pow] at hb
    rw [le_div_iff₀ (pow_pos hp₀ 9)] at hb
    convert hb using 1; push_cast; ring
  have hcount : (p-8:ℝ)^9 ≤ (H:ℝ) := by
    dsimp [H,Half]
    rw [Fintype.card_embedding_eq,ZMod.card,show Fintype.card Position=9 by decide]
    have hn := Nat.pow_sub_le_descFactorial p 9
    rw [show p+1-9=p-8 by omega] at hn
    have hh : (((p-8:ℕ):ℝ)^9) ≤ (p.descFactorial 9:ℝ) := by exact_mod_cast hn
    simpa [Nat.cast_sub (by omega : 8 ≤ p)] using hh
  have hcross : 1 ≤ (1+88/(p:ℝ))*(1-72/(p:ℝ)) := by
    field_simp; nlinarith
  rw [cube_card,Nat.cast_pow,div_le_iff₀ h₁]
  calc (p:ℝ)^9 ≤ (p:ℝ)^9*((1+88/(p:ℝ))*(1-72/(p:ℝ))) := by
         simpa only [mul_one] using mul_le_mul_of_nonneg_left hcross (pow_nonneg hp₀.le 9)
       _ = (1+88/(p:ℝ))*((p:ℝ)^9*(1-72/(p:ℝ))) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (hc.trans hcount) (by positivity)

/-- On the injective law both the symmetric and skew stars have the leading
price (1+88r)(1+√2)r/2, r=1/√p. -/
theorem physical {p : ℕ} [Fact p.Prime] [Nonempty (Half (ZMod p))] (hp : 400≤p) (h3 : p%4=3)
    (i j : Fin 3) (hij : i≠j) (f g : Half (ZMod p) → ℝ)
    (hf : (FiniteLaw.uniform _).expect f=0) (hg : (FiniteLaw.uniform _).expect g=0) :
    let μ := FiniteLaw.uniform (Half (ZMod p))
    let T := kernelForm μ μ (fun x y => star p (pack x i) (pack y j))
    let r := (√(p:ℝ))⁻¹
    let v := Prices.leading r*r/2*nrm μ f*nrm μ g
    |(T f g+T g f)/2|≤v ∧ |(T f g-T g f)/2|≤v := by
  intro μ T r v
  have b := Embedding.restrict (packing p) (fun x y => star p (x i) (y j)) ((1+√2)*r/2)
    (by rw [←cube_uniform]; exact oriented h3 i j hij) f g hf hg
  have hp₁ : (1:ℝ) ≤ p := by exact_mod_cast (show 1≤p by omega)
  have hs : 0<√(p:ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hsmall : 1/(p:ℝ) ≤ r := by
    rw [one_div]; exact inv_anti₀ hs ((Real.sqrt_le_iff).mpr ⟨hp₁.trans' (by norm_num),by nlinarith [mul_nonneg (sub_nonneg.mpr hp₁) (show 0≤(p:ℝ) by positivity)]⟩)
  have hrat : (Fintype.card (Fin 3 → Triple p):ℝ)/Fintype.card (Half (ZMod p)) ≤ 1+88*r := by
    apply (restriction_loss p hp).trans
    rw [div_eq_mul_one_div (88:ℝ)]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hsmall (by norm_num : (0:ℝ)≤88)) 1
  have hc : 0≤(1+√2)*r/2 := by dsimp [r]; positivity
  have up := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hrat hc) (Cuts.nrm_nonneg μ f)) (Cuts.nrm_nonneg μ g)
  have eq : (1+88*r)*((1+√2)*r/2)*nrm μ f*nrm μ g=v := by dsimp [v,Prices.leading]; ring
  exact ⟨b.1.trans (up.trans_eq eq),b.2.trans (up.trans_eq eq)⟩

end Sarkozy.RecordInduction.UpperRepair.Nine.Strict.Star
