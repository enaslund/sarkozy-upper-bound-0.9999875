module

public import Supplement.SelectedOrdinaryMarginalExpansion

/-! The only label-dependent error between each softened column and its hard count occurs
at the 24 exposed field values. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Marginal
open Finset Sarkozy.Labellings Sarkozy.ExtractionK Sarkozy.JointRows Sarkozy.SecondOrder
open PinnedSites (fixed augmented)
variable {p : ℕ} [Fact p.Prime]

theorem degree_N (d : Bool) (j : I) : (N d j).card=4+(pinNY (matrix d) j).card := by
  rw [N,card_disjSum]
  exact congrArg (·+(pinNY (matrix d) j).card) ((degrees false j).trans (by decide))

theorem scale_le (d : Bool) (j : I) : (2:ℝ)^(N d j).card≤1024 := by
  rw [degree_N,degrees];cases d <;> norm_num

theorem sig_pm (d : Bool) (j : I) {k : V} (m : k∈N d j) : sig d j k=1 ∨ sig d j k= -1 :=
  (sign_cases d j k).resolve_left ((neighborhood d j k).mp m)

theorem augmented_at {b x : Flat p} (hb : Function.Injective b) (good : x∈S b) (d : Bool) (j : I) (k : V) :
    augmented (M b) (pins b) x (matrix d) j (labels b x k)=sig d j k := by
  obtain ⟨inj,out,_⟩:=mem_pinLab_iff.mp good
  cases k with
  | inl i =>
    change (if b i∈M b then pins b j (b i) else _)=pinSign i j
    rw [ite_eq_left (mem_image_of_mem _ (mem_univ i))]
    exact PinnedSites.extra_at b hb _ i j
  | inr i =>
    change (if x i∈M b then _ else _)=matrix d i j
    rw [ite_eq_right (out i)]
    exact PinnedSites.extra_at x inj _ i j

theorem mem_column {b x : Flat p} (hb : Function.Injective b) (good : x∈S b) (d : Bool) (j : I) (z : ZMod p) :
    z∈D b x (matrix d) j ↔ z∉fixed (M b) x ∧
      ∀k∈N d j,quadraticChar (ZMod p) ((sig d j k:ZMod p)*(z-labels b x k))=1 := by
  change z∈pinAllowed (fixed (M b) x) (augmented (M b) (pins b) x (matrix d)) j ↔ _
  simp only [pinAllowed,mem_filter,mem_univ,true_and,and_congr_right_iff]
  intro _
  constructor
  · intro h k m
    simpa only [augmented_at hb good d j k] using h (labels b x k)
      ((augmented_at hb good d j k) ▸ (neighborhood d j k).mp m)
  · intro h t nz
    have m := PinnedSites.augmented_mem (matrix d) j t nz
    obtain ⟨k,e⟩ : ∃k : V,labels b x k=t := by
      rcases mem_union.mp m with old|new
      · obtain ⟨i,_,q⟩:=mem_image.mp old;exact ⟨.inl i,q⟩
      · obtain ⟨i,_,q⟩:=mem_image.mp new;exact ⟨.inr i,q⟩
    subst t
    rw [augmented_at hb good d j k] at nz ⊢
    exact h k ((neighborhood d j k).mpr nz)

theorem product_bounds (b x : Flat p) (d : Bool) (j : I) (z : ZMod p) :
    0≤columnProduct b x d j z ∧ columnProduct b x d j z≤1024 := by
  constructor
  · exact prod_nonneg fun _ _=>one_add_chi_nonneg _
  apply le_trans _ (scale_le d j)
  rw [←prod_const]
  apply prod_le_prod₀ (fun _ _=>one_add_chi_nonneg _) (fun k _=>?_ )
  rcases quadraticChar_isQuadratic (ZMod p) ((sig d j k:ZMod p)*(z-labels b x k)) with a|a|a <;> rw [a] <;> norm_num

theorem hard_value {b x : Flat p} (hb : Function.Injective b) (good : x∈S b) (d : Bool) (j : I) (z : ZMod p)
    (out : z∉fixed (M b) x) : columnProduct b x d j z=if z∈D b x (matrix d) j then 2^(N d j).card else 0 := by
  classical
  let L := N d j
  let χ := fun k : V=>quadraticChar (ZMod p) ((sig d j k:ZMod p)*(z-labels b x k))
  have factors (k : V) (m : k∈L) : (1+(χ k:ℝ))=if χ k=1 then 2 else 0 := by
    have inB : labels b x k∈fixed (M b) x := by
      cases k with
      | inl i => exact mem_union_left _ (mem_image_of_mem _ (mem_univ i))
      | inr i => exact mem_union_right _ (mem_image_of_mem _ (mem_univ i))
    have nz := mul_ne_zero (pin_char_cast_ne_zero (F:=ZMod p) (sig_pm d j m))
      (sub_ne_zero.mpr (fun eq : z=labels b x k=>out (eq ▸ inB)))
    rcases quadraticChar_dichotomy nz with e|e <;> change χ k=_ at e <;> norm_num [e]
  have mem : z∈D b x (matrix d) j ↔ ∀k∈L,χ k=1 := by exact (mem_column hb good d j z).trans (and_iff_right out)
  change (∏k∈L,(1+(χ k:ℝ)))=_
  rw [prod_congr rfl factors]
  by_cases h : ∀k∈L,χ k=1
  · rw [ite_eq_left (mem.mpr h),prod_congr rfl (fun k m=>ite_eq_left (h k m)),prod_const]
  · rw [ite_eq_right (fun m=>h (mem.mp m))]
    push Not at h
    obtain ⟨k,m,not⟩:=h
    exact prod_eq_zero m (ite_eq_right not)

theorem soft_count {b x : Flat p} (hb : Function.Injective b) (good : x∈S b) (d : Bool) (j : I) :
    |soft b x d j-2^(N d j).card*((D b x (matrix d) j).card:ℝ)/(p:ℝ)|≤24576/(p:ℝ) := by
  classical
  let P := columnProduct b x d j
  let B := fixed (M b) x
  let Q := D b x (matrix d) j
  let c := (2:ℝ)^(N d j).card
  have eq (z : ZMod p) : P z=(if z∈Q then c else 0)+(if z∈B then P z else 0) := by
    by_cases o : z∈B
    · have no : z∉Q := fun q=>(mem_column hb good d j z).mp q |>.1 <| o
      simp only [o,no,ite_false,ite_true,zero_add]
    · simpa only [o,ite_false,add_zero] using hard_value hb good d j z o
  have bcap : B.card≤24 := (card_union_le ..).trans (Nat.add_le_add (cap b) (card_image_le.trans (by decide : (univ : Finset I).card≤12)))
  have n0 : 0≤∑z∈B,P z := sum_nonneg fun z _=>(product_bounds b x d j z).1
  have n1 : (∑z∈B,P z)≤24576 := by
    calc _ ≤ ∑_z∈B,(1024:ℝ) := sum_le_sum fun z _=>(product_bounds b x d j z).2
         _ ≤ _ := by
           simp only [sum_const,nsmul_eq_mul]
           have bc : (B.card:ℝ)≤24 := by exact_mod_cast bcap
           linarith only [bc]
  have tot : ∑z,P z=(Q.card:ℝ)*c+∑z∈B,P z := by
    rw [sum_congr rfl (fun z _=>eq z),sum_add_distrib,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,←sum_filter,filter_mem_eq_inter,univ_inter]
  have pp : (0:ℝ)<p := Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  change |1/(p:ℝ)*(∑z,P z)-c*Q.card/p|≤_
  rw [tot,show 1/(p:ℝ)*((Q.card:ℝ)*c+∑z∈B,P z)-c*Q.card/p=(∑z∈B,P z)/p by ring,
    abs_div,abs_of_pos pp,abs_of_nonneg n0]
  exact div_le_div_of_nonneg_right n1 pp.le

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Marginal
