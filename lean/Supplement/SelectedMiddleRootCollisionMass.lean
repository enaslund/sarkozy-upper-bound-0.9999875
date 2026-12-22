module

public import Sarkozy.PositiveRoots.Bridge
public import Sarkozy.Cuts.CutInvariance

/-! The two coincidence probabilities in the proof of root normalization,
for the product of the two physical six-vertex component graph laws. -/

@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.Tilt

open Finset Sarkozy.PositiveRoots Sarkozy.Labellings Sarkozy.Cuts

abbrev Vertex := Fin 3 × Fin 2
abbrev Half (F : Type*) := Vertex → F
abbrev PairSpace (F : Type*) := Half F × Half F

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

noncomputable abbrev comp (h : (injLabellings F compGraph).Nonempty) := graphLaw compGraph h
noncomputable abbrev pairLaw (h : (injLabellings F compGraph).Nonempty) := (comp h).product (comp h)

omit [Field F] [Fintype F] [DecidableEq F] in
private theorem joined_inj {x : PairSpace F} (h₁ : Function.Injective x.1)
    (h₂ : Function.Injective x.2) (hd : ∀ u v, x.1 u ≠ x.2 v) : GInj x := by
  intro ⟨i,u⟩ ⟨j,v⟩ hij
  have hi := base_of_idx i
  have hj := base_of_idx j
  cases hb : (baseIdx i).1 <;> cases hc : (baseIdx j).1 <;>
    simp only [hb,hc,joinC,Bool.false_eq_true,↓reduceIte] at hi hj hij
  · obtain ⟨h,h'⟩ := Prod.mk.inj (h₂ hij)
    exact Prod.ext (hi.symm.trans ((congrArg oddBase h).trans hj)) h'
  · exact False.elim (hd _ _ hij.symm)
  · exact False.elim (hd _ _ hij)
  · obtain ⟨h,h'⟩ := Prod.mk.inj (h₁ hij)
    exact Prod.ext (hi.symm.trans ((congrArg evenBase h).trans hj)) h'

private def hit (x : PairSpace F) (uv : Vertex × Vertex) : ℝ := if x.1 uv.1 = x.2 uv.2 then 1 else 0

private theorem hit_prob (h : (injLabellings F compGraph).Nonempty) (uv : Vertex × Vertex) :
    (pairLaw h).expect (fun x => hit x uv) = 1 / (Fintype.card F : ℝ) := by
  rw [FiniteLaw.expect_product]
  have hc (x : Half F) : (comp h).expect (fun y => hit (x,y) uv) = 1/(Fintype.card F : ℝ) := by
    change (comp h).expect (fun y => (fun t => if x uv.1 = t then (1:ℝ) else 0) (y uv.2)) = _
    rw [graphLaw_vertex_uniform compGraph h uv.2 (fun t => if x uv.1 = t then (1:ℝ) else 0),FiniteLaw.expect_uniform]
    simp
  simp only [hc,FiniteLaw.expect_const]

/-- Total mass lost to global coincidences when the two independent components are joined. -/
theorem global_collision_mass (h : (injLabellings F compGraph).Nonempty) :
    ∑ x ∈ univ.filter (fun x : PairSpace F => ¬ GInj x), (pairLaw h).weight x ≤
      36 / (Fintype.card F : ℝ) := by
  classical
  have bound : ∀ x : PairSpace F, (if ¬GInj x then (pairLaw h).weight x else 0) ≤
      (pairLaw h).weight x * ∑ uv, hit x uv := by
    intro x
    have hz : ∀ uv, 0 ≤ hit x uv := fun _ => by unfold hit; split <;> norm_num
    by_cases hg : GInj x
    · simp only [hg,not_true_eq_false,↓reduceIte]
      exact mul_nonneg ((pairLaw h).nonneg _) (sum_nonneg fun u _ => hz u)
    simp only [hg,not_false_eq_true,↓reduceIte]
    by_cases hp : (pairLaw h).weight x = 0
    · simp only [hp,zero_mul,le_refl]
    have hm (b : Half F) (hb : (comp h).weight b ≠ 0) : Function.Injective b := by
      have : b ∈ injLabellings F compGraph := by
        by_contra hmem
        exact hb (by simp [comp,graphLaw,hmem])
      exact fun _ _ he => ((mem_injLabellings_iff_feasible _ _).mp this).1 _ (mem_univ _) _ (mem_univ _) he
    have hx : (comp h).weight x.1 ≠ 0 ∧ (comp h).weight x.2 ≠ 0 := mul_ne_zero_iff.mp hp
    have hex : ∃ u v, x.1 u = x.2 v := by
      by_contra! hnc
      exact hg (joined_inj (hm x.1 hx.1) (hm x.2 hx.2) hnc)
    obtain ⟨u,v,he⟩ := hex
    have hsum := single_le_sum (f := hit x) (fun a _ => hz a) (mem_univ (u,v))
    rw [show hit x (u,v)=1 by simp [hit,he]] at hsum
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hsum ((pairLaw h).nonneg x)
  rw [sum_filter]
  calc _ ≤ (pairLaw h).expect (fun x => ∑ uv,hit x uv) := sum_le_sum fun x _ => bound x
       _ = ∑ uv,(pairLaw h).expect (fun x => hit x uv) := Peyre.expect_sum _ _ _
       _ = 36 / (Fintype.card F : ℝ) := by simp only [hit_prob,sum_const,card_univ,
         show Fintype.card (Vertex×Vertex)=36 by decide +kernel,nsmul_eq_mul]; ring

def spike (j : Fin 3) (x : PairSpace F) : Prop :=
  let a := (x.1 ((scoreIdx j).1,0),x.1 ((scoreIdx j).1,1))
  let b := (x.2 ((scoreIdx j).2,0),x.2 ((scoreIdx j).2,1))
  b = a ∨ b = a.swap

instance (j : Fin 3) : DecidablePred (spike (F := F) j) := fun x => by unfold spike; infer_instance

/-- Mass of the two orientations of an equal unordered base pair, restricted to failed joins. -/
theorem equal_pair_mass (hm1 : quadraticChar F (-1) = -1)
    (h : (injLabellings F compGraph).Nonempty) (j : Fin 3) :
    ∑ x ∈ univ.filter (fun x : PairSpace F => ¬ GInj x ∧ spike j x), (pairLaw h).weight x ≤
      2 / ((Fintype.card F : ℝ)*((Fintype.card F : ℝ)-1)) := by
  classical
  let flag (a b : F×F) : ℝ := if b=a ∨ b=a.swap then 1 else 0
  have hb (a : F×F) : ∑ b ∈ distinctPairs F,flag a b ≤ 2 := calc
    _ ≤ ∑ b ∈ distinctPairs F,((if b=a then (1:ℝ) else 0)+(if b=a.swap then 1 else 0)) := by
      apply sum_le_sum; intro b _; dsimp only [flag]; split_ifs <;> first | norm_num <;> tauto
    _ ≤ 2 := by
      rw [sum_add_distrib,sum_ite_eq',sum_ite_eq']; split_ifs <;> norm_num
  have hinner (x : Half F) :
      (comp h).expect (fun y => if spike j (x,y) then (1:ℝ) else 0) ≤
        2 / ((Fintype.card F : ℝ)*((Fintype.card F : ℝ)-1)) := by
    change (comp h).expect (fun y => flag (x ((scoreIdx j).1,0),x ((scoreIdx j).1,1))
      (y ((scoreIdx j).2,0),y ((scoreIdx j).2,1))) ≤ _
    rw [comp_pair_marginal hm1 h,card_distinctPairs]
    have hc : (1:ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
    exact div_le_div_of_nonneg_right (hb _) (mul_nonneg (by positivity) (sub_nonneg.mpr hc.le))
  rw [sum_filter]
  calc _ ≤ (pairLaw h).expect (fun x => if spike j x then (1:ℝ) else 0) := by
         apply sum_le_sum; intro x _; by_cases hg : GInj x <;> by_cases hs : spike j x <;> simp [hg,hs,(pairLaw h).nonneg]
       _ ≤ _ := by
         rw [FiniteLaw.expect_product,← (comp h).expect_const (2 / ((Fintype.card F : ℝ)*((Fintype.card F : ℝ)-1)))]
         exact (comp h).expect_mono hinner

end Sarkozy.RecordInduction.MiddleRoot.Tilt
