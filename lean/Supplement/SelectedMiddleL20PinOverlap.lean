module

public import Supplement.SelectedMiddleL20PinPairs
public import Sarkozy.UpperReference.UpperStars

/-! Bound the complete error made by replacing the physical collision union
by the sum of its twenty nonvanishing single-pin terms (Section 20b).
All inputs and both norms use the uniform induced six-distinct half. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected
open Finset Sarkozy.Cuts Sarkozy.Labellings Sarkozy.L20Cap Sarkozy.Recentering

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
abbrev Source (F : Type*) [Field F] [Fintype F] [DecidableEq F] := CoreT F×PairT F

private def cslot : Fin 4→Fin 6 := ![0,1,4,5]
private def bslot : Fin 2→Fin 6 := ![2,3]

private theorem label_core (x : Source F) (i : Fin 4) : labels x (cslot i)=x.1.val i := by fin_cases i <;> rfl
private theorem label_pair (x : Source F) (i : Fin 2) : labels x (bslot i)=Completions.ends x.2 i := by fin_cases i <;> rfl

private theorem cross_zero (hm : quadraticChar F (-1)= -1) (x y : Source F) {i j : Fin 6}
    (h : (i,j)∉pins) (he : labels x i=labels y j) : Ksoft x y=0 := by
  have slots : ∀ i j : Fin 6,(i,j)∉pins →
      (∃ k l,i=cslot k ∧ j=bslot l) ∨ (∃ k l,i=bslot l ∧ j=cslot k) := by decide +kernel
  have rk (C : CoreT F) (b : PairT F) (k : Fin 4) (l : Fin 2) (hk : C.val k=Completions.ends b l) : Rk C b=0 := by
    have hz := Kz_core hm C.property k
    rw [hk] at hz
    fin_cases l
    · change Kz b.val.1 C.val*Kz b.val.2 C.val=0; exact mul_eq_zero_of_left hz _
    · change Kz b.val.1 C.val*Kz b.val.2 C.val=0; exact mul_eq_zero_of_right _ hz
  rcases slots i j h with ⟨k,l,rfl,rfl⟩ | ⟨k,l,rfl,rfl⟩
  · rw [label_core,label_pair] at he
    exact mul_eq_zero_of_left (rk _ _ _ _ he) _
  · rw [label_pair,label_core] at he
    exact mul_eq_zero_of_right _ (rk _ _ _ _ he.symm)

/-- The sum of the twenty same-type equalities against the full soft kernel. -/
noncomputable def singles (x y : Source F) : ℝ := ((hits (labels x) (labels y)).card:ℝ)*Ksoft x y

theorem singles_eq_sum (x y : Source F) : singles x y =
    ∑ e∈pins, (if labels x e.1=labels y e.2 then Ksoft x y else 0) := by
  rw [singles,hits,card_filter,Nat.cast_sum,sum_mul]
  apply sum_congr rfl; intro e _; split_ifs <;> simp_all

theorem difference (hm : quadraticChar F (-1)= -1) (x y : Source F) :
    singles x y - collK x y = excess (labels x) (labels y)*Ksoft x y := by
  unfold singles collK excess
  split_ifs with hDis hHit hHit
  · obtain ⟨e,he⟩ := hHit
    exact False.elim (hDis e.1 e.2 (mem_filter.mp he).2)
  · rw [not_nonempty_iff_eq_empty.mp hHit]; simp
  · ring
  · have h0 : Ksoft x y=0 := by
      unfold Disj at hDis
      push Not at hDis
      obtain ⟨i,j,he⟩ := hDis
      apply cross_zero hm x y _ he
      intro h
      exact hHit ⟨(i,j),mem_filter.mpr ⟨h,he⟩⟩
    simp [h0]

private theorem soft_range (hm : quadraticChar F (-1)= -1) (x y : Source F) :
    0≤ Ksoft x y ∧ Ksoft x y≤ 65536 := by
  have hr (C : CoreT F) (b : PairT F) : 0≤ Rk C b ∧ Rk C b≤ 256 :=
    ⟨mul_nonneg (Kz_nonneg hm C.property _) (Kz_nonneg hm C.property _),
      (mul_le_mul (Kz_le hm C.property _) (Kz_le hm C.property _) (Kz_nonneg hm C.property _) (by norm_num)).trans (by norm_num)⟩
  exact ⟨mul_nonneg (hr _ _).1 (hr _ _).1,(mul_le_mul (hr _ _).2 (hr _ _).2 (hr _ _).1 (by norm_num)).trans (by norm_num)⟩

private noncomputable def kernel (x y : Source F) := if Avoid x ∧ Avoid y then singles x y-collK x y else 0

private theorem kernel_bounds (hm : quadraticChar F (-1)= -1) (x y : Source F) :
    0≤ kernel x y ∧ kernel x y≤ 32768*pairCount (labels x) (labels y) := by
  unfold kernel
  split_ifs with h
  · have hi (z : Source F) (hz : Avoid z) : Function.Injective (labels z) := by
      have H := ((mem_injLabellings_iff_feasible G6 _).mp ((labels_mem _).2 hz)).1
      exact fun i j he => H i (mem_univ _) j (mem_univ _) he
    have hE := excess_le (labels x) (labels y) (hi x h.1) (hi y h.2)
    have h0 := excess_nonneg (labels x) (labels y)
    rw [difference hm]
    refine ⟨mul_nonneg h0 (soft_range hm x y).1,?_⟩
    have H := mul_le_mul_of_nonneg_left (soft_range hm x y).2 h0
    linarith only [H,hE]
  · exact ⟨le_rfl,mul_nonneg (by norm_num) (pairCount_nonneg _ _)⟩

variable [Nonempty (CoreT F)] [Nonempty (PairT F)]

/-- All multiple collisions on the physically conditioned half have bilinear
price at most 18,087,936/[p(p−1)], including the high-multiplicity overlaps. -/
theorem overlap_form (hm : quadraticChar F (-1)= -1) (h6 : 6≤ Fintype.card F) (f g : Source F→ℝ) :
    |kernelForm (halfLaw h6) (halfLaw h6) (fun x y => singles x y-collK x y) f g|≤
      (18087936/((Fintype.card F:ℝ)*(Fintype.card F-1)))*nrm (halfLaw h6) f*nrm (halfLaw h6) g := by
  let ν := halfLaw (F:=F) h6
  let c : ℝ := 18087936/((Fintype.card F:ℝ)*(Fintype.card F-1))
  have cp : (1:ℝ)<Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have hden : 0<(Fintype.card F:ℝ)*(Fintype.card F-1) := mul_pos (by linarith) (by linarith)
  have hc : 0≤ c := by unfold c; positivity
  let hn := injLabellings_G6_nonempty (F:=F) h6
  have R (x : Source F) : ν.expect (kernel x)≤ c := by
    apply (ν.expect_mono (fun y => (kernel_bounds hm x y).2)).trans
    rw [FiniteLaw.expect_const_mul]
    have he := pairs_row hm G6 hn (labels x)
    rw [graphLaw_eq_halfLaw h6 hn] at he
    exact (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ)≤ 32768)).trans_eq (by unfold c; ring)
  have C (y : Source F) : ν.expect (fun x => kernel x y)≤ c := by
    apply (ν.expect_mono (fun x => (kernel_bounds hm x y).2)).trans
    rw [FiniteLaw.expect_const_mul]
    have he := pairs_column hm G6 hn (labels y)
    rw [graphLaw_eq_halfLaw h6 hn] at he
    exact (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ)≤ 32768)).trans_eq (by unfold c; ring)
  have H := UpperReference.UpperStars.schur_kernel ν ν kernel (fun x y => (kernel_bounds hm x y).1) R C f g
  rw [←sq,Real.sqrt_sq hc] at H
  apply H.trans_eq' (congrArg abs ?_)
  rw [kernelForm_apply]
  apply halfLaw_expect_congr h6
  intro x hx
  rw [←FiniteLaw.expect_const_mul]
  apply halfLaw_expect_congr h6; intro y hy
  rw [kernel,ite_eq_left (And.intro hx hy)]
  ring

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected
