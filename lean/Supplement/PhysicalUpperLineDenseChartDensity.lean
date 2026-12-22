module

public import Supplement.PhysicalUpperLineDenseOldLaw
public import Supplement.PhysicalUpperSoftNineGradedLaw
public import Sarkozy.Variance.CharacterGraphLaw

/-! The internal signed prefix on eighteen labels is exactly a constant times the indicator of a feasible half. Its tilt is the physical half law. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Insertion
open Finset Sarkozy.Labellings Sarkozy.SpectralC Sarkozy.Cuts Sarkozy.FiveType.Blocks
open Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion (graphPrefix rectangle ordered pair pair_symm)
open Sarkozy.PartVLaws Sarkozy.PartVRecords

abbrev Coeff := I → I → ℚ

noncomputable abbrev channelH {p : ℕ} [Fact p.Prime] (D : Coeff) :=
  Hdense (F:=ZMod p) (fun i j => (D i j : ℝ))

theorem old_edges (k : Bool) : (∀ i j,|original k i j|≤1) ∧ (∀ i j,original k j i= -original k i j) ∧
    (∀ i j,(i,j)∈(halfGraph k).E ↔ original k i j=1) := by
  have unit_skew : ∀ s i j, |original s i j|≤1 ∧ original s j i= -original s i j := by decide +kernel
  refine ⟨fun i j => (unit_skew k i j).1,fun i j => (unit_skew k i j).2,?_⟩
  intro i j
  rw [half_edges]
  trans edge k i j=true
  · exact mem_twoLayerEdges _ _ _
  unfold original
  cases edge k i j <;> cases edge k j i <;> decide

def oriented (flip : Bool) (D : Coeff) : Coeff := fun i j => if flip then -D j i else D i j

variable {p : ℕ} [Fact p.Prime] {k : Bool}

private theorem prefix_eq {W : Type*} [Fintype W] [LinearOrder W] (G : OrientedGraph W)
    (D : W → W → ℚ) (unit : ∀ i j,|D i j|≤1) (skew : ∀ i j,D j i= -D i j)
    (edges : ∀ i j,(i,j)∈G.E ↔ D i j=1) (signed : ∀ i j,D i j=0 ∨ D i j=1 ∨ D i j= -1)
    (h3 : p%4=3) (x : W → ZMod p) :
    (graphPrefix D unit univ).value x = if x∈injLabellings (ZMod p) G
      then ∏ i : W,∏ j : W,if i<j ∧ D i j≠0 then 2 else 1 else 0 := by
  have member : x∈injLabellings (ZMod p) G ↔ Set.InjOn x (univ : Finset W) ∧
      ∀ i j,(i,j)∈G.E → quadraticChar (ZMod p) (x j-x i)=1 := by
    simp only [injLabellings,mem_filter,mem_univ,true_and,Feasible,forall_const,Prod.forall,coe_univ,Set.injOn_univ]
    rfl
  simp only [graphPrefix]
  by_cases hx : x∈injLabellings (ZMod p) G
  · obtain ⟨hinj,success⟩ := member.mp hx
    rw [ite_eq_left hx,ite_eq_left hinj]
    unfold rectangle
    apply prod_congr rfl
    intro i _
    apply prod_congr rfl
    intro j _
    by_cases lt : i<j
    · simp only [lt,true_and,ordered,ite_true]
      rcases signed i j with hz|hp|hm
      · simp [pair,hz]
      · have c : chiRe (x j-x i)=1 := by simp [chiRe,success i j ((edges i j).mpr hp)]
        norm_num [pair,hp,c]
      · have rev : D j i=1 := by rw [skew i j,hm]; norm_num
        have c : chiRe (x i-x j)=1 := by simp [chiRe,success j i ((edges j i).mpr rev)]
        rw [pair_symm h3 D skew x j i]
        norm_num [pair,hm,rev,c]
    · simp only [ordered,lt,false_and,ite_false]
  · rw [ite_eq_right hx]
    by_cases hinj : Set.InjOn x (univ : Finset W)
    · rw [ite_eq_left hinj]
      have violated : ¬ ∀ i j,(i,j)∈G.E → quadraticChar (ZMod p) (x j-x i)=1 :=
        fun all => hx (member.mpr ⟨hinj,all⟩)
      push Not at violated
      obtain ⟨i,j,e,bad⟩ := violated
      have ne : i≠j := fun h => G.loopless j (h ▸ e)
      have diff : x j-x i≠0 := sub_ne_zero.mpr fun same => ne (hinj (mem_univ _) (mem_univ _) same.symm)
      have neg := (quadraticChar_dichotomy diff).resolve_left bad
      have fail : pair D x i j=0 := by simp [pair,(edges i j).mp e,chiRe,neg]
      rcases lt_or_gt_of_ne ne with lt|lt
      · exact prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ j) (by simpa only [ordered,lt,ite_true] using fail))
      · exact prod_eq_zero (mem_univ j) (prod_eq_zero (mem_univ i) (by
          simpa only [ordered,lt,ite_true,pair_symm h3 D skew x i j] using fail))
    · rw [ite_eq_right hinj]

noncomputable def internalScale (k : Bool) : ℝ :=
  ∏ i : I,∏ j : I,if i<j ∧ original k i j≠0 then 2 else 1

noncomputable def internal (p : ℕ) [Fact p.Prime] (k : Bool) : (I → ZMod p) → ℝ :=
  (graphPrefix (original k) (old_edges k).1 univ).value

theorem internal_eq (h3 : p%4=3) (k : Bool) (x : I → ZMod p) :
    internal p k x=if x∈injLabellings (ZMod p) (halfGraph k) then internalScale k else 0 := by
  apply prefix_eq _ _ _ (old_edges k).2.1 (old_edges k).2.2 _ h3 x
  intro i j
  unfold original
  cases edge k i j <;> cases edge k j i <;> decide

noncomputable abbrev flat (p : ℕ) [Fact p.Prime] := FiniteLaw.uniform (I → ZMod p)

theorem flat_density (h3 : p%4=3) (hn : (injLabellings (ZMod p) (G k)).Nonempty)
    (f : (I → ZMod p) → ℝ) :
    (flat p).expect (fun x => internal p k x*f x) =
      (flat p).expect (internal p k)*(halfLaw hn).expect f := by
  let A := injLabellings (ZMod p) (halfGraph k)
  let C := internalScale k
  have eval (g : (I → ZMod p) → ℝ) : (flat p).expect (fun x => internal p k x*g x) =
      C*(∑ x ∈ A,g x)/(Fintype.card (I → ZMod p):ℝ) := by
    rw [FiniteLaw.expect_uniform]
    simp only [internal_eq h3,ite_mul,zero_mul,sum_ite_mem,univ_inter,←mul_sum]
    rfl
  have mass := eval (fun _ => 1)
  simp only [mul_one,sum_const,nsmul_eq_mul] at mass
  have pos : (A.card:ℝ)≠0 := by exact_mod_cast (card_pos.mpr (chart_nonempty hn)).ne'
  rw [eval,mass,SpecData.graphLaw_expect' _ _]
  change _=(_/_)*(_/(A.card:ℝ))
  field_simp
  rfl

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Insertion
