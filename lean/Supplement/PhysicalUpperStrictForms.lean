module

public import Supplement.PhysicalUpperStrictDeletion
public import Supplement.PhysicalUpperStrictNormalizer

/-! Centered form of the normalized six-query SS law before marginal repair. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Strict

open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.PositiveRoots
open Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles

variable {p : ℕ} [Fact p.Prime] [Nonempty (Half (ZMod p))]

noncomputable def rawDensity (φ : Pattern) (x y : Half (ZMod p)) : ℝ :=
  64*(indicator φ x y:ℝ)/normalizer p φ

/-- The strict pair law has precisely this density on the two independent
uniform halves, including at pairs rejected by a queried equality. -/
theorem raw_pair_weight (φ : Pattern) (x y : Half (ZMod p)) :
    (FiniteLaw.uniform _).weight x*(FiniteLaw.uniform _).weight y*rawDensity φ x y=pairWeight φ x y := by
  let n := (Fintype.card (Half (ZMod p)):ℝ)
  have hn : n≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have row (a : Half (ZMod p)) : rowMass φ a=64*(mass true φ a:ℝ)/n := by
    rw [rowMass,FiniteLaw.expect_const_mul,FiniteLaw.expect_uniform,←Nat.cast_sum,←mass_row]
    dsimp [n];ring
  have hz : normalizer p φ=64*(pairCount (F:=ZMod p) φ:ℝ)/n^2 := by
    rw [normalizer,FiniteLaw.expect_uniform]
    simp_rw [row]
    rw [←sum_div,←mul_sum,←Nat.cast_sum]
    dsimp [pairCount,n];ring
  change n⁻¹ * n⁻¹ * (64*(indicator φ x y:ℝ)/normalizer p φ) = _
  rw [hz,pairWeight]
  by_cases hc : pairCount (F:=ZMod p) φ=0
  · simp [hc]
  · have hc' : (pairCount (F:=ZMod p) φ:ℝ)≠0 := Nat.cast_ne_zero.mpr hc
    field_simp

private theorem combine {T T' S S' D D' a b : ℝ} (h : T=S+D) (h' : T'=S'+D')
    (hs : |(S+S')/2|≤a) (ha : |(S-S')/2|≤a) (hd : |D|≤b) (hd' : |D'|≤b) :
    |(T+T')/2|≤a+b ∧ |(T-T')/2|≤a+b ∧ |T|≤2*a+b := by
  rcases abs_le.mp hs with ⟨hs₁,hs₂⟩
  rcases abs_le.mp ha with ⟨ha₁,ha₂⟩
  rcases abs_le.mp hd with ⟨hd₁,hd₂⟩
  rcases abs_le.mp hd' with ⟨hd₃,hd₄⟩
  simp only [abs_le]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

/-- Full, symmetric and skew centered bounds on all actual nine-label tests,
at the exact normalizing mass of this SS pattern. -/
theorem raw_forms (hp : 400≤p) (h3 : p%4=3) (φ : Pattern) (f g : Half (ZMod p) → ℝ)
    (hf : (FiniteLaw.uniform _).expect f=0) (hg : (FiniteLaw.uniform _).expect g=0) :
    let μ := FiniteLaw.uniform (Half (ZMod p))
    let T := kernelForm μ μ (rawDensity φ)
    let r := (√(p:ℝ))⁻¹
    let s := Prices.leading r*r/2
    let b := 294/(p:ℝ)
    let n := nrm μ f*nrm μ g
    |(T f g+T g f)/2| ≤ (s+b)/normalizer p φ*n ∧
    |(T f g-T g f)/2| ≤ (s+b)/normalizer p φ*n ∧ |T f g| ≤ (2*s+b)/normalizer p φ*n := by
  intro μ T r s b n
  let S := fun x y => Star.star p (Star.pack x (source φ)) (Star.pack y (target φ))
  let N := fun x y : Half (ZMod p) => ∑ M∈Layer.masks51,ssTerm M (readActive (source φ) x) (readActive (target φ) y)
  let I := fun x y : Half (ZMod p) => 64*(indicator φ x y:ℝ)
  let K := kernelForm μ μ
  let D := fun f' g' => K N f' g' - K (removed φ) f' g'
  have dec : (fun x y => I x y+removed φ x y) = fun x y => (1+S x y)+N x y :=
    funext fun x => funext fun y => (soft_strict φ x y).symm.trans (soft_eq φ x y)
  have decomp (u v) (hu : μ.expect u=0) : K I u v=K S u v+D u v := by
    have h := congrArg (fun W => K W u v) dec
    dsimp only [K] at h
    rw [Layer.kernelForm_add_kernel,Layer.kernelForm_add_kernel,Layer.kernelForm_add_kernel,Layer.kernelForm_const_one,hu,zero_mul,zero_add] at h
    dsimp only [K,D]; linarith only [h]
  have rem (u v) : |D u v| ≤ b*(nrm μ u*nrm μ v) := by
    apply (abs_sub _ _).trans
    have h := physical_nonstars (p:=p) (by omega) (source φ) (target φ) u v
    have d := physical_deletion φ u v
    apply (add_le_add h d).trans_eq
    dsimp only [μ,b]; ring
  have hstar := Star.physical hp h3 (source φ) (target φ) ((ss_queries φ).1) f g hf hg
  have st : |(K S f g+K S g f)/2| ≤ s*n ∧ |(K S f g-K S g f)/2| ≤ s*n := by
    simpa only [s,n,mul_assoc] using hstar
  have hh := combine (decomp f g hf) (decomp g f hg) st.1 st.2 (rem f g)
    (by simpa only [mul_comm (nrm μ g) (nrm μ f)] using rem g f)
  have hr : (400:ℝ)≤p := by exact_mod_cast hp
  have hz : 0<normalizer p φ := lt_of_lt_of_le (sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith)))
    (normalizer_lower φ (by omega) h3)
  have he (u v) : T u v=K I u v/normalizer p φ := Layer.kernelForm_div_const μ μ I _ u v
  rw [he,he,←add_div,←sub_div]
  have normdiv (x : ℝ) : |x/normalizer p φ/2|=|x/2|/normalizer p φ := by
    rw [div_right_comm,abs_div,abs_of_pos hz]
  rw [normdiv,normdiv,abs_div (K I f g) (normalizer p φ),abs_of_pos hz]
  have divcost {x a : ℝ} (hh : x≤a*n) : x/normalizer p φ ≤ a/normalizer p φ*n := by
    exact (div_le_div_of_nonneg_right hh hz.le).trans_eq (by ring)
  exact ⟨divcost (hh.1.trans_eq (by ring)),divcost (hh.2.1.trans_eq (by ring)),
    divcost (hh.2.2.trans_eq (by ring))⟩

end Sarkozy.RecordInduction.UpperRepair.Nine.Strict
