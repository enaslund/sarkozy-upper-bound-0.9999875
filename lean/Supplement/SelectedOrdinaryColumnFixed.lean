module

public import Supplement.SelectedOrdinaryColumnTrace
public import Supplement.SelectedOrdinaryMarginalColumns

/-! The old-only part of one signed column is its hard four-pin cell, up to the twelve excluded field values. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Column
open Finset Sarkozy.SecondOrder Sarkozy.ExtractionK Sarkozy.JointRows Sarkozy.Labellings Marginal
variable {p : ℕ} [Fact p.Prime]

def oldN (j : I) : Key := (pinNY pinSign j).disjSum (∅ : Finset I)

theorem old_subset (d : Bool×I) : oldN d.2 ⊆ N d.1 d.2 := by
  rintro (i|i) h
  · exact inl_mem_disjSum.mpr (inl_mem_disjSum.mp h)
  · exact False.elim (notMem_empty i (inr_mem_disjSum.mp h))

theorem old_iff (d : Bool×I) (T : Key) :
    T⊆oldN d.2 ↔ T⊆N d.1 d.2 ∧ ¬T.toRight.Nonempty := by
  constructor
  · intro s;refine ⟨s.trans (old_subset d),?_⟩
    rintro ⟨i,m⟩;exact notMem_empty i (inr_mem_disjSum.mp (s (mem_toRight.mp m)))
  · rintro ⟨s,n⟩ (i|i) m
    · exact inl_mem_disjSum.mpr (inl_mem_disjSum.mp (s m))
    · exact (n ⟨i,mem_toRight.mpr m⟩).elim

theorem old_card (j : I) : (oldN j).card=4 := by
  rw [oldN,card_disjSum,card_empty,add_zero];exact degrees false j

noncomputable def value (b : Flat p) (d : Bool×I) (z : ZMod p) : ℝ :=
  ∏k∈oldN d.2,(1+((quadraticChar (ZMod p) ((sig d.1 d.2 k:ZMod p)*(z-labels b (fun _=>0) k)):ℤ):ℝ))

theorem fixed_eq (h3 : p%4=3) (b : Flat p) (d : Bool×I) :
    fixedPart d b=(1/(p:ℝ))*∑z,value b d z := by
  let U := oldN d.2
  have sub : U.powerset⊆allTerms := (powerset_mono.mpr (old_subset d)).trans (subset_all d.1 d.2)
  have fst : fixedPart d b = ∑T∈U.powerset,fixedTerm d b T := by
    symm;apply sum_subset sub
    intro T _ out
    by_cases mov : T.toRight.Nonempty
    · simp only [fixedTerm,mov,ite_true]
    · have fail : ¬T⊆N d.1 d.2 := fun n=>out (mem_powerset.mpr ((old_iff d T).mpr ⟨n,mov⟩))
      simp only [fixedTerm,mov,ite_false,coeff,term_zero fail,Int.cast_zero,zero_mul]
  have char (k : Marginal.V) : ((quadraticChar (ZMod p) ((sig d.1 d.2 k:ℤ):ZMod p):ℤ):ℝ)=(sig d.1 d.2 k:ℝ) := by
    rcases sign_cases d.1 d.2 k with h|h|h <;> rw [h] <;> norm_num [Sarkozy.JointRows.PaleyGauss.chi_neg_one h3]
  rw [fst]
  unfold value
  simp_rw [prod_one_add]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro T m
  have mov := ((old_iff d T).mp (mem_powerset.mp m)).2
  rw [fixedTerm,ite_eq_right mov]
  have h:=starW_signs (labels b (fun _=>0)) T (fun k=>(sig d.1 d.2 k:ZMod p))
  simpa only [char,coeff,term,Int.cast_prod] using h.symm

theorem value_bounds (b : Flat p) (d : Bool×I) (z : ZMod p) : 0≤value b d z ∧ value b d z≤16 := by
  unfold value
  constructor
  · exact prod_nonneg fun _ _=>one_add_chi_nonneg _
  · rw [show (16:ℝ)=∏_k∈oldN d.2,(2:ℝ) by rw [prod_const,old_card];norm_num]
    apply prod_le_prod₀ (fun _ _=>one_add_chi_nonneg _) (fun k _=>?_)
    rcases quadraticChar_isQuadratic (ZMod p) ((sig d.1 d.2 k:ZMod p)*(z-labels b (fun _=>0) k)) with a|a|a <;> rw [a] <;> norm_num

theorem value_outside {b : Flat p} (hb : Function.Injective b) (d : Bool×I) (z : ZMod p) (out : z∉M b) :
   value b d z=if z∈A b d.2 then 16 else 0 := by
  let U := oldN d.2
  let f := fun k : Marginal.V=>quadraticChar (ZMod p) ((sig d.1 d.2 k:ZMod p)*(z-labels b (fun _=>0) k))
  have fac (k : Marginal.V) (m : k∈U) : (1+(f k:ℝ))=if f k=1 then 2 else 0 := by
    have inM : labels b (fun _=>0) k∈M b := by
      cases k with
      | inl i => exact mem_image_of_mem _ (mem_univ i)
      | inr i => exact (notMem_empty i (inr_mem_disjSum.mp m)).elim
    have nz := mul_ne_zero (pin_char_cast_ne_zero (F:=ZMod p) (sig_pm d.1 d.2 (old_subset d m)))
      (sub_ne_zero.mpr (fun e : z=labels b (fun _=>0) k=>out (e ▸ inM)))
    rcases quadraticChar_dichotomy nz with e|e <;> change f k=_ at e <;> norm_num [e]
  have mem : z∈A b d.2 ↔ ∀k∈U,f k=1 := by
    change z∈pinAllowed (M b) (pins b) d.2 ↔ _
    simp only [pinAllowed,mem_filter,mem_univ,true_and,and_iff_right out]
    constructor
    · rintro h (i|i) m
      · have v := h (b i)
        rw [show pins b d.2 (b i)=pinSign i d.2 from PinnedSites.extra_at b hb ..] at v
        exact v ((mem_filter.mp (inl_mem_disjSum.mp m)).2)
      · exact (notMem_empty i (inr_mem_disjSum.mp m)).elim
    · intro h t nz
      obtain ⟨i,_,e⟩ := mem_image.mp (pin_mem b d.2 t nz)
      subst t
      rw [show pins b d.2 (b i)=pinSign i d.2 from PinnedSites.extra_at b hb ..] at nz ⊢
      exact h (.inl i) (inl_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,nz⟩))
  change (∏k∈U,(1+(f k:ℝ)))=_
  rw [prod_congr rfl fac]
  by_cases h : ∀k∈U,f k=1
  · rw [ite_eq_left (mem.mpr h),prod_congr rfl (fun k m=>ite_eq_left (h k m)),prod_const]
    change (2:ℝ)^(oldN d.2).card=16
    rw [old_card];norm_num
  · rw [ite_eq_right (fun m=>h (mem.mp m))];push Not at h
    obtain ⟨k,m,n⟩:=h
    exact prod_eq_zero m (ite_eq_right n)

theorem fixed_count (h3 : p%4=3) {b : Flat p} (hb : Function.Injective b) (d : Bool×I) :
    |fixedPart d b-16*((A b d.2).card:ℝ)/(p:ℝ)|≤192/(p:ℝ) := by
  let P:=value b d
  let B:=M b
  let Q:=A b d.2
  have eq (z : ZMod p) : P z=(if z∈Q then 16 else 0)+(if z∈B then P z else 0) := by
    by_cases o : z∈B
    · have no : z∉Q := fun q=>(mem_filter.mp q).2.1 o
      simp only [o,no,ite_false,ite_true,zero_add]
    · simpa only [o,ite_false,add_zero,P] using value_outside hb d z o
  have n0 : 0≤∑z∈B,P z := sum_nonneg fun z _=>(value_bounds b d z).1
  have n1 : (∑z∈B,P z)≤192 := by
    calc _ ≤ ∑_z∈B,(16:ℝ) := sum_le_sum fun z _=>(value_bounds b d z).2
         _ ≤ _ := by
           simp only [sum_const,nsmul_eq_mul]
           have bc : (B.card:ℝ)≤12 := by exact_mod_cast cap b
           linarith only [bc]
  have tot : ∑z,P z=(Q.card:ℝ)*16+∑z∈B,P z := by
    rw [sum_congr rfl (fun z _=>eq z),sum_add_distrib,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,←sum_filter,filter_mem_eq_inter,univ_inter]
  have pp : (0:ℝ)<p := Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  rw [fixed_eq h3]
  change |1/(p:ℝ)*(∑z,P z)-16*Q.card/p|≤_
  rw [tot,show 1/(p:ℝ)*((Q.card:ℝ)*16+∑z∈B,P z)-16*Q.card/p=(∑z∈B,P z)/p by ring,
    abs_div,abs_of_pos pp,abs_of_nonneg n0]
  exact div_le_div_of_nonneg_right n1 pp.le

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Column
