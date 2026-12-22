module

public import Supplement.PhysicalUpperSoftNineGradedLaw
public import Sarkozy.Variance.CharacterGraphLaw

/-! The internal ordered-edge density on nine uniform coordinates is a
constant times the indicator of an injective labelling of the physical graph.
Tilting by it gives the same half law used by the star and collision bounds. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
open Finset Sarkozy.Labellings Sarkozy.SpectralC Sarkozy.Cuts Sarkozy.FiveType.Blocks
variable {p : ℕ} [Fact p.Prime] {k : Fin 3}

noncomputable def internalScale (k : Fin 3) : ℝ :=
  ∏ i : I,∏ j : I,if i<j ∧ old k i j≠0 then 2 else 1

theorem internalScale_pos (k : Fin 3) : 0 < internalScale k :=
  prod_pos fun i _ => prod_pos fun j _ => by split <;> norm_num

noncomputable def internal (p : ℕ) [Fact p.Prime] (k : Fin 3) : (I → ZMod p) → ℝ :=
  (graphPrefix (old k) (old_edges k).1 univ).value

theorem internal_eq (h3 : p%4=3) (k : Fin 3) (x : I → ZMod p) :
    internal p k x=if x∈injLabellings (ZMod p) (halfGraph k) then internalScale k else 0 := by
  have signed (i j : I) : old k i j=0 ∨ old k i j=1 ∨ old k i j= -1 := by
    revert i j
    fin_cases k <;> decide +kernel
  have edges := (old_edges k).2.2
  have skew := (old_edges k).2.1
  have member : x∈injLabellings (ZMod p) (halfGraph k) ↔ Set.InjOn x (univ : Finset I) ∧
      ∀ i j,(i,j)∈(halfGraph k).E → quadraticChar (ZMod p) (x j-x i)=1 := by
    simp only [injLabellings,mem_filter,mem_univ,true_and,Feasible,forall_const,Prod.forall,coe_univ,Set.injOn_univ]
    rfl
  change (if Set.InjOn x (univ : Finset I) then rectangle (old k) univ x else 0)=_
  by_cases hx : x∈injLabellings (ZMod p) (halfGraph k)
  · obtain ⟨hinj,success⟩ := member.mp hx
    rw [ite_eq_left hx,ite_eq_left hinj]
    unfold rectangle internalScale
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
      · have rev : old k j i=1 := by rw [skew i j,hm]; norm_num
        have c : chiRe (x i-x j)=1 := by simp [chiRe,success j i ((edges j i).mpr rev)]
        rw [pair_symm h3 (old k) skew x j i]
        norm_num [pair,hm,rev,c]
    · simp only [ordered,lt,false_and,ite_false]
  · rw [ite_eq_right hx]
    by_cases hinj : Set.InjOn x (univ : Finset I)
    · rw [ite_eq_left hinj]
      have violated : ¬ ∀ i j,(i,j)∈(halfGraph k).E → quadraticChar (ZMod p) (x j-x i)=1 :=
        fun all => hx (member.mpr ⟨hinj,all⟩)
      push Not at violated
      obtain ⟨i,j,e,bad⟩ := violated
      have ne : i≠j := fun h => (halfGraph k).loopless j (h ▸ e)
      have diff : x j-x i≠0 := sub_ne_zero.mpr fun same => ne (hinj (mem_univ _) (mem_univ _) same.symm)
      have neg := (quadraticChar_dichotomy diff).resolve_left bad
      have fail : pair (old k) x i j=0 := by simp [pair,(edges i j).mp e,chiRe,neg]
      rcases lt_or_gt_of_ne ne with lt|lt
      · exact prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ j) (by simpa only [ordered,lt,ite_true] using fail))
      · exact prod_eq_zero (mem_univ j) (prod_eq_zero (mem_univ i) (by
          simpa only [ordered,lt,ite_true,pair_symm h3 (old k) skew x i j] using fail))
    · rw [ite_eq_right hinj]

noncomputable abbrev flat (p : ℕ) [Fact p.Prime] := FiniteLaw.uniform (I → ZMod p)

theorem flat_density (h3 : p%4=3) (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty)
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

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
