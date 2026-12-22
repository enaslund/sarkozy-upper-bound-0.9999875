module

public import Supplement.SelectedMiddleL20OddGeometry
public import Sarkozy.Variance.RootMarginal

/-! Count the fibres of the first two odd labels in the actual chamber. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Completions.Odd
open Finset Sarkozy.Labellings Sarkozy.L20Cap Sarkozy.Variance.RootMarginal
variable {p : ℕ} [Fact p.Prime]

theorem card_offDiag_real {α : Type*} [DecidableEq α] (s : Finset α) :
    (s.offDiag.card:ℝ)=(s.card:ℝ)*(s.card-1) := by
  rw [offDiag_card,Nat.cast_sub (Nat.le_mul_self _),Nat.cast_mul]; ring

def coord {α : Type*} : Bool → α×α → α
  | false, a => a.1
  | true, a => a.2

private theorem sliced {α : Type*} [DecidableEq α] (s : Finset α) (i : Bool) (v : α) :
    (s.offDiag.filter (fun a => coord i a=v)).card ≤ s.card-1 := by
  classical
  by_cases hv : v∈s
  · rw [←card_erase_of_mem hv]
    apply card_le_card_of_injOn (fun a => coord (!i) a)
    · intro a ha
      obtain ⟨ha,he⟩ := mem_filter.mp ha
      obtain ⟨h0,h1,h01⟩ := mem_offDiag.mp ha
      cases i <;> simp_all [coord]; tauto
    · intro a ha b hb h
      obtain ⟨_,e⟩ := mem_filter.mp ha
      obtain ⟨_,e'⟩ := mem_filter.mp hb
      apply Prod.ext <;> cases i <;> simp_all [coord]
  · have he : (s.offDiag.filter (fun a => coord i a=v))=∅ := by
      apply filter_eq_empty_iff.mpr
      intro a ha e; obtain ⟨h0,h1,_⟩ := mem_offDiag.mp ha
      apply hv; cases i <;> simp_all [coord]
    rw [he,card_empty]; omega

theorem options_bounds (w : WeilBound (F p)) (b : PairT (F p)) {a : F p×F p}
    (ha : a∈(successors b).offDiag) {q r : ℝ} (hq : q=1/(p:ℝ)) (hr : r=1/Real.sqrt p)
    (h : 0 < 1-upsTimes q r-16*q) :
    ((p:ℝ)/16)^2*((1-upsMinus q r)*(1-upsMinus q r-16*q)) ≤ (options b a).offDiag.card ∧
      ((options b a).offDiag.card:ℝ)≤((p:ℝ)/16)^2*(1+upsPlus q r)^2 := by
  have hp : (0:ℝ)<p := by exact_mod_cast (Fact.out (p:=p.Prime)).pos
  obtain ⟨u,l,_⟩ := signed_nbhd_bounds w (beta b a) (beta_inj ha) signs
    (fun k => by fin_cases k <;> decide) ∅
  rw [ZMod.card] at u l
  change ((options b a).card:ℝ)≤_ at u
  change _≤((options b a).card:ℝ) at l
  have u' : ((options b a).card:ℝ)≤p/16*(1+upsPlus q r) := by
    simpa only [upsPlus,hq,hr,mul_one_div] using u
  have l' : (p:ℝ)/16*(1-upsMinus q r)≤(options b a).card := by
    simpa only [upsMinus,hq,hr,mul_one_div] using l
  have eq : (p:ℝ)/16*(1-upsMinus q r-16*q)=p/16*(1-upsMinus q r)-1 := by
    rw [hq]; field_simp
  have qpos : 0<q := by rw [hq]; positivity
  have ppos : 0<(p:ℝ)/16 := by positivity
  have fpos : 0<1-upsMinus q r-16*q := by unfold upsTimes at h; unfold upsMinus; linarith
  have l2 : (p:ℝ)/16*(1-upsMinus q r-16*q) ≤ ((options b a).card:ℝ)-1 := by linarith
  have prod := mul_le_mul l' l2 (mul_pos ppos fpos).le (Nat.cast_nonneg _)
  have up2 := mul_le_mul u' u' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans u')
  rw [card_offDiag_real]; constructor <;> nlinarith only [prod,up2,Nat.cast_nonneg (α:=ℝ) (options b a).card]

theorem total_lower (h3 : p%4=3) (w : WeilBound (F p)) (b : PairT (F p)) {q r : ℝ}
    (hq : q=1/(p:ℝ)) (hr : r=1/Real.sqrt p) (h : 0<1-upsTimes q r-16*q) :
    (successors b).card*((successors b).card-1:ℝ)*((p:ℝ)/16)^2*
      ((1-upsMinus q r)*(1-upsMinus q r-16*q))≤(odd b).card := by
  have e := expansion h3 b (fun _ => 1)
  simp only [sum_const,nsmul_one,mul_one] at e
  have e' : ((odd b).card:ℝ)=∑a∈(successors b).offDiag,((options b a).offDiag.card:ℝ) := by exact_mod_cast e
  rw [e']
  refine (sum_le_sum (s := (successors b).offDiag) (fun a ha => (options_bounds w b ha hq hr h).1)).trans_eq' ?_
  rw [sum_const,nsmul_eq_mul,card_offDiag_real]; ring

theorem front_atom (h3 : p%4=3) (hp7 : 7<p) (w : WeilBound (F p)) (b : PairT (F p)) {q r : ℝ}
    (hq : q=1/(p:ℝ)) (hr : r=1/Real.sqrt p) (h : 0<1-upsTimes q r-16*q) (i : Bool) (v : F p) :
    (((odd b).filter fun C => coord i (first C)=v).card:ℝ) ≤ aP q r*(odd b).card := by
  classical
  have hp : (0:ℝ)<p := by exact_mod_cast (Fact.out (p:=p.Prime)).pos
  have hk : 4*((successors b).card:ℝ)=(p:ℝ)-3 := by exact_mod_cast common_count h3 b
  have hs : 1≤(successors b).card := by
    have : (7:ℝ)<p := by exact_mod_cast hp7
    have : (1:ℝ)≤(successors b).card := by linarith
    exact_mod_cast this
  apply rootMarginal_prob_le_aP hp hq hk (by rw [hr]; positivity) h (total_lower h3 w b hq hr h)
  have e := expansion h3 b (fun a => if coord i a=v then 1 else 0)
  simp only [sum_boole,Nat.cast_id,mul_ite,mul_one,mul_zero,←sum_filter] at e
  rw [e,Nat.cast_sum]
  refine (sum_le_sum (s := (successors b).offDiag.filter (fun a => coord i a=v))
    (fun a ha => (options_bounds w b (mem_filter.mp ha).1 hq hr h).2)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa only [Nat.cast_sub hs,Nat.cast_one] using (Nat.cast_le (α:=ℝ)).mpr (sliced (successors b) i v)

end Sarkozy.RecordInduction.MiddleRoot.L20.Completions.Odd
