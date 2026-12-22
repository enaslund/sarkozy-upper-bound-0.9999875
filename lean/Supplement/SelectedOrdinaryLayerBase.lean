module

public import Supplement.SelectedUpperRowOrdinaryLayerCells

/-! Strict ordinary two-layer exterior laws throughout the selected-prime range. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Base
open Finset Sarkozy.Labellings Sarkozy.ExtractionK Sarkozy.JointRows Sarkozy.JointRows.StarOps
  Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.Peyre Sarkozy.JointRows.PaleyGauss
variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem sqrt_floor (hp : 10^14≤p) : (10:ℝ)^7≤√(p:ℝ) := by
  apply (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr
  have big : (10:ℝ)^14≤p := by exact_mod_cast hp
  linarith only [big]

omit [Fact p.Prime] in
theorem rate (hp : 10^14≤p) : (√(p:ℝ))⁻¹≤1/10^7 := by
  rw [←one_div];exact one_div_le_one_div_of_le (by norm_num) (sqrt_floor hp)

theorem size (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b) (j : I) :
    (p:ℝ)≤κ*((A b j).card:ℝ) := by
  have h := (abs_le.mp (old_counts W hb j)).1
  have t := mul_le_mul_of_nonneg_right (sqrt_floor hp) (Real.sqrt_nonneg (p:ℝ))
  rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at t
  dsimp only [κ,c]
  linarith only [h,t,sqrt_floor hp]

theorem positive (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
    (j : I) : (A b j).Nonempty := by
  apply card_pos.mp
  have h := size hp W hb j
  dsimp only [κ,c] at h
  have pos : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  exact_mod_cast (show 0<((A b j).card:ℝ) by linarith only [h,pos])

noncomputable abbrev sites (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
    (j : I) := Coll.unifOn (A b j) (positive hp W hb j)

theorem density (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b) (j : I) (t : ZMod p) :
    (sites hp W hb j).weight t≤κ/(p:ℝ) := by
  have a : 0<((A b j).card:ℝ) := by exact_mod_cast (positive hp W hb j).card_pos
  have p0 : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  change (if t∈A b j then ((A b j).card:ℝ)⁻¹ else 0)≤_
  split
  · rw [←one_div,div_le_div_iff₀ a p0,one_mul];exact size hp W hb j
  · positivity

theorem disjoint_sites (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
    (i j : I) (ne : ¬overlap i j) (t : ZMod p) (nz : (sites hp W hb i).weight t≠0) : (sites hp W hb j).weight t=0 := by
  have hi : t∈A b i := by by_contra n;exact nz (ite_eq_right n)
  apply ite_eq_right
  intro hj
  obtain ⟨k,hk⟩ := opposite i j ne
  have ai := (mem_filter.mp hi).2.2 (b k)
  have aj := (mem_filter.mp hj).2.2 (b k)
  rw [show pins b i (b k)=pinSign k i from PinnedSites.extra_at b hb ..] at ai
  rw [show pins b j (b k)=pinSign k j from PinnedSites.extra_at b hb ..] at aj
  have pm (i : I) (u : pinSign k i=1 ∨ pinSign k i= -1) (eq : pinSign k i≠0 →
      quadraticChar (ZMod p) ((pinSign k i:ZMod p)*(t-b k))=1) :
      quadraticChar (ZMod p) (t-b k)=quadraticChar (ZMod p) (pinSign k i:ZMod p) :=
    (pin_cond_iff u _).mp (eq (by rcases u with u|u <;> rw [u] <;> decide))
  rcases hk with ⟨u,v⟩|⟨u,v⟩
  · have z := (pm i (.inl u) ai).symm.trans (pm j (.inr v) aj)
    rw [u,v] at z
    norm_num [chi_neg_one h3] at z
  · have z := (pm j (.inl v) aj).symm.trans (pm i (.inr u) ai)
    rw [u,v] at z
    norm_num [chi_neg_one h3] at z

theorem strict_mass (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b) :
    1-1/10^6≤prob (blockLaw (sites hp W hb)) Function.Injective := by
  have p0 : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have e := Cuts.prob_injective_ge (sites hp W hb) (κ:=κ) (fun i t=>by rw [ZMod.card];exact density hp W hb i t)
  rw [show (Fintype.card I).choose 2=66 by decide,ZMod.card] at e
  have le : (66:ℝ)*κ/(p:ℝ)≤1/10^6 := (div_le_iff₀ p0).mpr (by
    have h : (10:ℝ)^14≤p := by exact_mod_cast hp
    norm_num only [κ,c];linarith only [h])
  norm_num only [Nat.cast_ofNat] at e
  rw [←mul_div_assoc] at e
  apply le_trans _ e
  norm_num [κ,c] at le ⊢
  linarith only [le]

theorem strict_pos (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b) : (S b).Nonempty := by
  have h : 0<prob (blockLaw (sites hp W hb)) Function.Injective :=
    (by norm_num : (0:ℝ)<1-1/10^6).trans_le (strict_mass hp W hb)
  rw [show S b=Coll.strictSet (A b) from strict ..]
  by_contra e
  have z := not_nonempty_iff_eq_empty.mp e
  have mass := strict_fraction (A b) (positive hp W hb)
  rw [z,card_empty,Nat.cast_zero] at mass
  have vol : 0<volume (A b) := prod_pos fun i _=>by exact_mod_cast (positive hp W hb i).card_pos
  exact (mul_pos h vol).ne' mass

noncomputable abbrev law (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b) :=
  Coll.unifOn (S b) (strict_pos hp W hb)

theorem law_tail_eq (hp : cutoff≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b) :
    law (small hp) W hb=OrdinaryLayer.law hp W hb := rfl

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Base
