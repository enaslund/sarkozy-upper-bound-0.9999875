module

public import Supplement.SelectedUpperRowOrdinaryLayerPair
public import Supplement.SelectedUpperRowTwinMatchTailPins

/-! Fixed middle labels give four signed conditions per site. Sites attached
to different objects of one three-cycle cannot charge the same field value. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer
open Finset Sarkozy.Labellings Sarkozy.ExtractionK Sarkozy.JointRows Sarkozy.JointRows.StarOps
  Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.Peyre Sarkozy.JointRows.PaleyGauss
variable {p : ℕ} [Fact p.Prime]

abbrev cutoff : ℕ := 10^60
noncomputable abbrev c : ℝ := 1001/1000
noncomputable abbrev κ : ℝ := (4*c)^2

omit [Fact p.Prime] in
theorem sqrt_floor (hp : cutoff≤p) : (10:ℝ)^30≤√(p:ℝ) := by
  apply (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr
  have big : (10:ℝ)^60≤p := by exact_mod_cast hp
  linarith only [big]

omit [Fact p.Prime] in
theorem rate (hp : cutoff≤p) : (√(p:ℝ))⁻¹≤1/10^30 := by
  rw [←one_div];exact one_div_le_one_div_of_le (by norm_num) (sqrt_floor hp)

omit [Fact p.Prime] in
theorem small (hp : cutoff≤p) : 10^14≤p := (by norm_num [cutoff] : 10^14≤cutoff).trans hp

theorem old_counts (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b) (j : I) :
    |16*((A b j).card:ℝ)-p|≤10*√(p:ℝ)+199 := by
  have h := PinnedSites.graded W (M b) (pins b) (pin_signs hb) (pin_mem b) j
  change |2^(pinCount (pins b) j)*((A b j).card:ℝ)-p|≤_ at h
  rw [pin_degree hb] at h
  norm_num only [gradedA,gradedB] at h
  simp only [ite_false] at h
  linarith only [h,show ((M b).card:ℝ)≤12 by exact_mod_cast cap b]

theorem size (hp : cutoff≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b) (j : I) :
    (p:ℝ)≤κ*((A b j).card:ℝ) := by
  have h := (abs_le.mp (old_counts W hb j)).1
  have t := mul_le_mul_of_nonneg_right (sqrt_floor hp) (Real.sqrt_nonneg (p:ℝ))
  rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at t
  dsimp only [κ,c]
  linarith only [h,t,sqrt_floor hp]

theorem positive (hp : cutoff≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
    (j : I) : (A b j).Nonempty := by
  apply card_pos.mp
  have h := size hp W hb j
  dsimp only [κ,c] at h
  have pos : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  exact_mod_cast (show 0<((A b j).card:ℝ) by linarith only [h,pos])

noncomputable abbrev sites (hp : cutoff≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
    (j : I) := Coll.unifOn (A b j) (positive hp W hb j)

theorem density (hp : cutoff≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b) (j : I) (t : ZMod p) :
    (sites hp W hb j).weight t≤κ/(p:ℝ) := by
  have a : 0<((A b j).card:ℝ) := by exact_mod_cast (positive hp W hb j).card_pos
  have p0 : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  change (if t∈A b j then ((A b j).card:ℝ)⁻¹ else 0)≤_
  split
  · rw [←one_div,div_le_div_iff₀ a p0,one_mul];exact size hp W hb j
  · positivity

theorem disjoint_sites (hp : cutoff≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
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

theorem strict (B : Finset (ZMod p)) (pin : PinnedSites.PinsN 12 p) :
    pinLab B pin=Coll.strictSet (pinAllowed B pin) := by
  ext y;rw [mem_pinLab];simp only [Coll.strictSet,mem_filter,mem_univ,true_and];rfl

theorem strict_mass (hp : cutoff≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b) :
    1-1/10^6≤prob (blockLaw (sites hp W hb)) Function.Injective := by
  have p0 : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have e := Cuts.prob_injective_ge (sites hp W hb) (κ:=κ) (fun i t=>by rw [ZMod.card];exact density hp W hb i t)
  rw [show (Fintype.card I).choose 2=66 by decide,ZMod.card] at e
  have le : (66:ℝ)*κ/(p:ℝ)≤1/10^6 := (div_le_iff₀ p0).mpr (by
    have h : (10:ℝ)^60≤p := by exact_mod_cast hp
    norm_num only [κ,c];linarith only [h])
  norm_num only [Nat.cast_ofNat] at e
  rw [←mul_div_assoc] at e
  apply le_trans _ e
  norm_num [κ,c] at le ⊢
  linarith only [le]

noncomputable def volume (A : I→Finset (ZMod p)) : ℝ := ∏ j, ((A j).card:ℝ)

theorem strict_fraction (A : I→Finset (ZMod p)) (hA : ∀ j,(A j).Nonempty) :
    let μ := FiniteLaw.pi fun j=>Coll.unifOn (A j) (hA j)
    prob μ Function.Injective * volume A = (Coll.strictSet A).card := by
  intro μ
  let Q := fun y : Flat p=>Function.Injective y
  have wt (y : Flat p) : μ.weight y*ind Q y =
      if y∈Coll.strictSet A then (volume A)⁻¹ else 0 := by
    rw [show μ.weight y=_ from Coll.product_allowed_weight A hA y]
    simp only [Coll.strictSet,mem_filter,mem_univ,true_and]
    by_cases z : Function.Injective y <;> by_cases a : ∀j,y j∈A j <;>
      simp [Q,z,a,ind,volume]
  have v : volume A≠0 := (prod_pos (fun i _=>by exact_mod_cast (hA i).card_pos)).ne'
  change (∑ y,μ.weight y*ind Q y)*volume A=_
  simp_rw [wt]
  rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,mul_assoc,inv_mul_cancel₀ v,mul_one]


theorem strict_pos (hp : cutoff≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b) : (S b).Nonempty := by
  have h : 0<prob (blockLaw (sites hp W hb)) Function.Injective :=
    (by norm_num : (0:ℝ)<1-1/10^6).trans_le (strict_mass hp W hb)
  rw [show S b=Coll.strictSet (A b) from strict ..]
  by_contra e
  have z := not_nonempty_iff_eq_empty.mp e
  have mass := strict_fraction (A b) (positive hp W hb)
  rw [z,card_empty,Nat.cast_zero] at mass
  have vol : 0<volume (A b) := prod_pos fun i _=>by exact_mod_cast (positive hp W hb i).card_pos
  exact (mul_pos h vol).ne' mass

noncomputable abbrev law (hp : cutoff≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b) :=
  Coll.unifOn (S b) (strict_pos hp W hb)

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer
