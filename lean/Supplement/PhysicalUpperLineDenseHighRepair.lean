module

public import Supplement.PhysicalUpperLineDenseHighRows
public import Supplement.PhysicalUpperAdditiveLawUnique

/-! A sharper sup bound for the potentials of the same corrected dense law
at p≥2^216. The weighted-square uniqueness theorem identifies its law
with the one selected using any valid correction estimates. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.High
open Finset Sarkozy.Labellings Sarkozy.PartV Sarkozy.F7Repair Sarkozy.Recentering Sarkozy.UpperComparison
set_option exponentiation.threshold 2048
variable {p : ℕ} [Fact p.Prime] (v : Fin 3) (a : Fin 4) (hp : P3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) (G (isRL v))).Nonempty)
    (hn₂ : (injLabellings (ZMod p) (fullGraph (isRL v))).Nonempty)

theorem deficits (high : 2^216≤p) (x : I → ZMod p) :
    let ν := rawPair v a hp h3 w hn
    let m := oldMarginal hn₂
    |m.weight x-mX ν x|≤(1/2^87)*mX ν x ∧ |m.weight x-mY ν x|≤(1/2^87)*mY ν x := by
  have raw := Insertion.raw_weights v a hp h3 w hn x
  dsimp only
  rw [Insertion.old_weight hn hn₂ h3 x,raw.1,raw.2]
  by_cases hx : x∈injLabellings (ZMod p) (halfGraph (isRL v))
  · have old := normalized_close (old_row high h3 w hn x hx) (old_normalizer high h3 w hn)
    have new (flip : Bool) := normalized_close (component_row high h3 w v a hn x hx flip) (component_normalizer high h3 w v a hn)
    have diff {b c : ℝ} (hb : close 90 b) (hc : close 90 c) (d : ℝ) (d0 : 0≤d) : |d*b-d*c| ≤ (1/2^87)*(d*c) := by
      rw [←mul_sub,abs_mul,abs_of_nonneg d0,mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ d0
      exact abs_le.mpr ⟨by linarith only [hb.1,hc.2,hc.1],by linarith only [hb.2,hc.1]⟩
    exact ⟨diff old (new false) _ ((halfLaw hn).nonneg _),diff old (new true) _ ((halfLaw hn).nonneg _)⟩
  · have zero : (halfLaw hn).weight x=0 := ite_eq_right hx
    simp only [zero,zero_mul,sub_self,abs_zero,mul_zero,le_refl,and_self]

/-- Upper bound for the 224-term potential on the actual residual. -/
private theorem scalar {e : ℝ} (he : e ≤ (1+1/4)/2^87) :
    denseFN 224 (1/2^87) (2^720) (1/4) e ≤ 1/2^78 := by
  calc _ ≤ denseFN 224 (1/2^87) (2^720) (1/4) ((1+1/4)/2^87) := by unfold denseFN; gcongr
       _ ≤ _ := by norm_num [denseFN]

theorem potentials (high : 2^216≤p) (D : ComponentEstimates v hp h3 w hn hn₂) :
    let ν := rawPair v a hp h3 w hn
    let Q := correctedComponent v hp h3 w hn hn₂ D a
    ∃ f g : (I → ZMod p) → ℝ, (∀ x,|f x|≤1/2^78) ∧ (∀ y,|g y|≤1/2^78) ∧
      ∀ x y,Q.law.weight (x,y)=ν.weight (x,y)*(1+f x+g y) := by
  let ν := rawPair v a hp h3 w hn
  let m := oldMarginal hn₂
  have small := deficits v a hp h3 w hn hn₂ high
  have minor := (selected_half_moments v a hp h3 w hn).disjoint_lower v a hn hp h3 w
  have core := Nine.Soft.Stars.Insertion.residual_of_deficits ν m (by norm_num : (0:ℝ)≤1/2^87)
    (by norm_num : (0:ℝ)≤1/4) small
  have paid := scalar (core.trans_eq (by ring))
  let tight : LE.InvariantEstimates ν m := {
    U := 1/2^87
    K := 2^720
    ρ := 1/4
    N := 224
    N_pos := by decide
    K_nonneg := by positivity
    ρ_nonneg := by norm_num
    ρ_lt := by norm_num
    density_left := fun x => (small x).1
    density_right := fun x => (small x).2
    contract := fun g hg => raw_contract_of_disjoint v a hp h3 w hn minor g hg.1
    density_sup := raw_pair_density v a hn hp h3 w
    gate := by linarith only [paid] }
  obtain ⟨q⟩ := tight.exists_invariant_coupling
  dsimp only
  rw [(correctedComponent v hp h3 w hn hn₂ D a).law_unique q]
  obtain ⟨f,g,hf,hg,rep⟩ := q.additive
  exact ⟨f,g,fun x => (hf x).trans paid,fun x => (hg x).trans paid,rep⟩

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.High
