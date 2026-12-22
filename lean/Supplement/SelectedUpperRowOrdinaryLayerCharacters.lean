module

public import Supplement.SelectedUpperRowOrdinaryLayerCells
public import Supplement.SelectedUpperRowPinnedCharacterPair
public import Supplement.SelectedUpperRowLayerJointVerifiedCovariance

/-! Single and double character moments in a physical four-pin cell. A center
coinciding with a signed pin is constant under that cell, so its centered
covariance vanishes. The off-diagonal bound consequently applies on the whole field. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer
open Finset Sarkozy.Labellings Sarkozy.ExtractionK Sarkozy.FiveType Sarkozy.FiveType.Blocks
  Sarkozy.JointRows Sarkozy.JointRows.StarOps Sarkozy.JointRows.PaleyGauss
variable {p : ℕ} [Fact p.Prime]
abbrev Roots (b : Flat p) (i : I) := ↥(pinRoots (pins b) i)
abbrev dir (b : Flat p) (i : I) (t : Roots b i) : ℤ := quadraticChar (ZMod p) (pins b i t:ZMod p)

theorem pin_pm {b : Flat p} (hb : Function.Injective b) (i : I) (a : Roots b i) :
    pins b i a=1 ∨ pins b i a= -1 := (pin_signs hb _ _).resolve_left (mem_filter.mp a.2).2

theorem eq_admissible {b : Flat p} (hb : Function.Injective b) (i : I) :
    A b i=admissible (Subtype.val : Roots b i→ZMod p) (dir b i) (M b) := by
  ext t
  simp only [A,pinAllowed,admissible,mem_filter,mem_univ,true_and,and_congr_right_iff]
  intro _
  constructor
  · exact fun h a=>(pin_cond_iff (pin_pm hb i a) _).mp (h _ (mem_filter.mp a.2).2)
  · intro h v nz
    have m : v∈pinRoots (pins b) i := mem_filter.mpr ⟨mem_univ _,nz⟩
    exact (pin_cond_iff (pin_pm hb i ⟨v,m⟩) _).mpr (h ⟨v,m⟩)

theorem first_sum (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b) (i : I) (t : ZMod p)
    (ht : t∉pinRoots (pins b) i) :
    16*|((∑x∈A b i,quadraticChar (ZMod p) (x-t):ℤ):ℝ)|≤44*√(p:ℝ)+214 := by
  have h := character_admissible_bound W (Subtype.val : Roots b i→ZMod p) Subtype.val_injective (dir b i)
    (fun a=>pin_char_pm (pin_pm hb i a)) (M b) (fun a=>pin_mem b i _ (mem_filter.mp a.2).2)
    t (fun a e=>ht (e ▸ a.2))
  have card : Fintype.card (Roots b i)=4 := (Fintype.card_coe _).trans (pin_degree hb i)
  rw [←eq_admissible hb i,card] at h
  norm_num only [softCountError,gradedB,gradedA,ZMod.card] at h
  simp only [ite_false] at h
  linarith only [h,show ((M b).card:ℝ)≤12 by exact_mod_cast cap b]

theorem second_sum (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b) (i : I) (t v : ZMod p)
    (ht : t∉pinRoots (pins b) i) (hv : v∉pinRoots (pins b) i) (ne : t≠v) :
    16*|((∑x∈A b i,quadraticChar (ZMod p) (x-t)*quadraticChar (ZMod p) (x-v):ℤ):ℝ)|≤176*√(p:ℝ)+260 := by
  have h := pair_admissible_bound W (Subtype.val : Roots b i→ZMod p) Subtype.val_injective (dir b i)
    (fun a=>pin_char_pm (pin_pm hb i a)) (M b) (fun a=>pin_mem b i _ (mem_filter.mp a.2).2)
    v t ne (fun a e=>ht (e ▸ a.2)) (fun a e=>hv (e ▸ a.2))
  have card : Fintype.card (Roots b i)=4 := (Fintype.card_coe _).trans (pin_degree hb i)
  rw [←eq_admissible hb i,card] at h
  norm_num only [softCountError,gradedB,gradedA,ZMod.card] at h
  simp only [ite_false] at h
  linarith only [h,show ((M b).card:ℝ)≤12 by exact_mod_cast cap b]

theorem mean (hp : cutoff≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
    (i : I) (t : ZMod p) (out : t∉pinRoots (pins b) i) : |mchi (sites hp W hb i) t|≤100*(√(p:ℝ))⁻¹ := by
  let R := √(p:ℝ)
  have R0 : 0<R := (by norm_num : (0:ℝ)<10^30).trans_le (sqrt_floor hp)
  have sq : R*R=(p:ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have cn : 0<((A b i).card:ℝ) := by exact_mod_cast (positive hp W hb i).card_pos
  have h := first_sum W hb i t out
  have sz := size hp W hb i
  dsimp only [κ,c] at sz
  apply (PinCoordinate.mchi_unifOn_le _ _ _).trans
  rw [div_le_iff₀ cn,←div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ R0]
  simp only [Int.cast_sum] at h ⊢
  have Rb := mul_le_mul_of_nonneg_right (sqrt_floor hp) R0.le
  nlinarith only [mul_le_mul_of_nonneg_right h R0.le,sz,sq,Rb]

theorem mean_on_sites (hp : cutoff≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
    (i j : I) (t : ZMod p) (nz : (sites hp W hb i).weight t≠0) : |mchi (sites hp W hb j) t|≤100*(√(p:ℝ))⁻¹ := by
  have mem : t∈A b i := by by_contra h;exact nz (ite_eq_right h)
  exact mean hp W hb j t (fun h=>(mem_filter.mp mem).2.1 (pin_mem b j t (mem_filter.mp h).2))

theorem gam_pin (hp : cutoff≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
    (i : I) (t v : ZMod p) (ht : t∈pinRoots (pins b) i) : gam (sites hp W hb i) t v=0 := by
  let ν := sites hp W hb i
  let z : ℝ := -(dir b i ⟨t,ht⟩:ℝ)
  have const (a : ZMod p) (nz : ν.weight a≠0) : chiR p (t-a)=z := by
    have ha : a∈A b i := by by_contra n;exact nz (ite_eq_right n)
    have eq := (pin_cond_iff (pin_pm hb i ⟨t,ht⟩) (a-t)).mp ((mem_filter.mp ha).2.2 t (mem_filter.mp ht).2)
    change (quadraticChar (ZMod p) (t-a):ℝ)= -(quadraticChar (ZMod p) (pins b i t:ZMod p):ℝ)
    exact_mod_cast (ReservedFold.chi_rev h3 a t).trans (congrArg Neg.neg eq)
  have m : mchi ν t=z := (expect_congr_supp ν (f:=fun a=>chiR p (t-a)) (g:=fun _=>z) const).trans (ν.expect_const _)
  change ν.expect (fun a=>phi ν t a*phi ν v a)=0
  rw [←ν.expect_const 0]
  exact expect_congr_supp ν fun a h=>by simp only [phi,const a h,m,sub_self,zero_mul]

theorem cov_decay (hp : cutoff≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
    (i : I) (t v : ZMod p) (ne : t≠v) : |gam (sites hp W hb i) t v|≤1000*(√(p:ℝ))⁻¹ := by
  let ν := sites hp W hb i
  let r := (√(p:ℝ))⁻¹
  have hr : 0≤r := by positivity
  by_cases ht : t∈pinRoots (pins b) i
  · rw [gam_pin hp h3 W hb i t v ht,abs_zero];positivity
  by_cases hv : v∈pinRoots (pins b) i
  · rw [gam_comm,gam_pin hp h3 W hb i v t hv,abs_zero];positivity
  have castSum : (∑a∈A b i,chiR p (t-a)*chiR p (v-a))=
      ((∑a∈A b i,quadraticChar (ZMod p) (a-t)*quadraticChar (ZMod p) (a-v):ℤ):ℝ) := by
    push_cast
    apply sum_congr rfl
    intro a _
    unfold chiR
    rw [ReservedFold.chi_rev h3 a t,ReservedFold.chi_rev h3 a v,Int.cast_neg,Int.cast_neg,neg_mul_neg]
  have expect : |ν.expect (fun a=>chiR p (t-a)*chiR p (v-a))|≤300*r := by
    rw [PinCoordinate.expect_unifOn]
    have cn : 0<((A b i).card:ℝ) := by exact_mod_cast (positive hp W hb i).card_pos
    have R0 : 0<√(p:ℝ) := (by norm_num : (0:ℝ)<10^30).trans_le (sqrt_floor hp)
    rw [castSum,abs_div,abs_of_pos cn,div_le_iff₀ cn,show 300*r=300/√(p:ℝ) by rfl,div_mul_eq_mul_div,le_div_iff₀ R0]
    have sz := size hp W hb i
    dsimp only [κ,c] at sz
    have cost := mul_le_mul_of_nonneg_right (second_sum W hb i t v ht hv ne) R0.le
    nlinarith only [cost,sz,Real.mul_self_sqrt (Nat.cast_nonneg p),mul_le_mul_of_nonneg_right (sqrt_floor hp) R0.le]
  have t1 := mean hp W hb i t ht
  have v1 := mean hp W hb i v hv
  have product := mul_le_mul t1 v1 (abs_nonneg _) (show 0≤100*r by positivity)
  rw [LayerFold.Joint.Certificate.gam_center_field]
  apply (abs_sub ..).trans
  rw [abs_mul]
  apply (add_le_add expect product).trans
  nlinarith only [mul_le_mul_of_nonneg_right (rate hp) hr,hr]

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer
