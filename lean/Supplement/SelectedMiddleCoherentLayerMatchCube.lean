module

public import Supplement.SelectedMiddleCoherentLayerMatchFibres
public import Sarkozy.L20Cap.Mellin

/-! Any signed character monomial with a triangular k-matching gains k
Paley factors on independent cubes, even when the two cubes have different
dimensions. The other vertices contribute bounded multipliers on each slice. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.Matching
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.Extraction Sarkozy.Influence Sarkozy.L20Cap

variable {p k : ℕ} [Fact p.Prime]
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

abbrev Rest (l : Fin k ↪ I) := {i : I // ∀ a,l a ≠ i}

def place (l : Fin k ↪ I) : Rest l ⊕ Fin k → I := Sum.elim Subtype.val l

noncomputable def indices (l : Fin k ↪ I) : (Rest l ⊕ Fin k)≃I := by
  apply Equiv.ofBijective (place l)
  constructor
  · intro v w e
    cases v with
    | inl a =>
      cases w with
      | inl b => exact congrArg Sum.inl (Subtype.ext e)
      | inr b => exact (a.property b e.symm).elim
    | inr a =>
      cases w with
      | inl b => exact (b.property a e).elim
      | inr b => exact congrArg Sum.inr (l.injective e)
  · intro i
    by_cases h : ∃ a,l a=i
    · obtain ⟨a,ha⟩ := h;exact ⟨.inr a,ha⟩
    · exact ⟨.inl ⟨i,fun a e=>h ⟨a,e⟩⟩,rfl⟩

noncomputable def separate (l : Fin k ↪ I) : (I→ZMod p)≃(Rest l→ZMod p)×(Fin k→ZMod p) where
  toFun x := (fun i=>x i.val, fun a=>x (l a))
  invFun y := Sum.elim y.1 y.2 ∘ (indices l).symm
  left_inv x := by
    funext i;obtain ⟨u,rfl⟩ := (indices l).surjective i
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    cases u <;> rfl
  right_inv y := by
    apply Prod.ext <;> funext i
    · change Sum.elim y.1 y.2 ((indices l).symm (indices l (.inl i)))=_
      rw [Equiv.symm_apply_apply];rfl
    · change Sum.elim y.1 y.2 ((indices l).symm (indices l (.inr i)))=_
      rw [Equiv.symm_apply_apply];rfl

theorem split_prod {M : Type*} [CommMonoid M] (l : Fin k ↪ I) (f : I→M) :
    (∏ i,f i)=(∏ i : Rest l,f i.val)*(∏ a,f (l a)) := by
  rw [←(indices l).prod_comp f,Fintype.prod_sum_type]
  rfl

noncomputable def graph (E : I→J→Bool) (x : I→ZMod p) (y : J→ZMod p) : ℝ :=
  ∏ i,∏ j,if E i j then chi (y j-x i) else 1

omit [DecidableEq I] [DecidableEq J] in
theorem graph_abs (E : I→J→Bool) (x : I→ZMod p) (y : J→ZMod p) : |graph E x y|≤1 := by
  unfold graph
  rw [abs_prod]
  apply prod_le_one₀ (fun _ _=>abs_nonneg _)
  intro i _
  rw [abs_prod]
  apply prod_le_one₀ (fun _ _=>abs_nonneg _)
  intro j _
  split
  · exact abs_chi_le_one _
  · norm_num

omit [DecidableEq J] in
theorem graph_left (l : Fin k ↪ I) (E : I→J→Bool) (x : I→ZMod p) (y : J→ZMod p) :
    graph E x y=graph (fun (i : Rest l) j=>E i.val j) (separate l x).1 y *
      graph (fun a j=>E (l a) j) (separate l x).2 y := by unfold graph;exact split_prod l _

omit [DecidableEq I] in
theorem graph_right (r : Fin k ↪ J) (E : I→J→Bool) (x : I→ZMod p) (y : J→ZMod p) :
    graph E x y=graph (fun i (j : Rest r)=>E i j.val) x (separate r y).1 *
      graph (fun i a=>E i (r a)) x (separate r y).2 := by
  unfold graph
  simp_rw [split_prod r]
  rw [prod_mul_distrib]
  rfl

private theorem witness_eq (E : Fin k→Fin k→Bool) (x y : Fin k→ZMod p) :
    graph E x y=witnessKernel (univ.filter (fun ij : Fin k×Fin k=>E ij.1 ij.2)) (fun _ _=> (1:ZMod p)) x y := by
  unfold graph witnessKernel
  rw [prod_filter,Fintype.prod_prod_type]
  simp only [one_mul]
  rfl

theorem cube_matching (hp : p≠2) (E : I→J→Bool) (l : Fin k ↪ I) (r : Fin k ↪ J)
    (hd : ∀ a,E (l a) (r a)=true) (ht : ∀ a b,E (l a) (r b)=true → a≤b) :
    Bound (cube p I) (cube p J) (graph E) ((Real.sqrt p)⁻¹^k) := by
  let G := fun (x : (Rest l→ZMod p)×(Fin k→ZMod p)) (y : (Rest r→ZMod p)×(Fin k→ZMod p)) =>
    graph E ((separate l).symm x) ((separate r).symm y)
  have hG : Bound (U _) (U _) G ((Real.sqrt p)⁻¹^k) := by
    change Bound (FiniteLaw.uniform (_×_)) (FiniteLaw.uniform (_×_)) G _
    rw [←FiniteLaw.uniform_product,←FiniteLaw.uniform_product]
    apply bound_fibres _ _ _ _ _ (by positivity); intro u v
    let core := fun a b=>E (l a) (r b)
    let m := graph (fun (i : Rest l) (j : Rest r)=>E i.val j.val) u v
    let L := fun x=>m*graph (fun a (j : Rest r)=>E (l a) j.val) x v
    let R := fun y=>graph (fun (i : Rest l) a=>E i.val (r a)) u y
    have eq : (fun x y=>G (u,x) (v,y)) = fun x y=>L x*R y*graph core x y := by
      funext x y
      unfold G
      rw [graph_left l,graph_right r,graph_right r]
      simp only [Equiv.apply_symm_apply]
      dsimp only [m,L,R,core];ring
    rw [eq]
    apply bound_arms _ _ _ (by positivity)
    · intro f g
      have W := triangular_bound (p:=p) hp (univ.filter (fun ij : Fin k×Fin k=>core ij.1 ij.2))
        (fun i=>mem_filter.mpr ⟨mem_univ _,hd i⟩) (fun i j h=>ht i j (mem_filter.mp h).2) f g
      have gk : graph (p:=p) core = witnessKernel (univ.filter (fun ij : Fin k×Fin k=>core ij.1 ij.2)) (fun _ _=> (1:ZMod p)) := funext (fun x=>funext (fun y=>witness_eq core x y))
      rw [gk];exact W
    · intro x
      dsimp only [L,m];rw [abs_mul]
      exact (mul_le_mul (graph_abs _ _ _) (graph_abs _ _ _) (abs_nonneg _) zero_le_one).trans (by norm_num)
    · exact graph_abs _ u
  intro f g
  have h := bound_reindex (separate l) (separate r) G hG f g
  simpa only [G,Equiv.symm_apply_apply] using h

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.Matching
