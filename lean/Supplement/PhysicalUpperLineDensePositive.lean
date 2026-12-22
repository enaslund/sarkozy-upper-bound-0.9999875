module

public import Supplement.PhysicalUpperLineDenseHalf
public import Sarkozy.PartVRecords.DenseComparison
public import Sarkozy.PartVLaws.Labellable
public import Sarkozy.TraceMixing.Paley

/-! Positivity of the dense LE and EL normalizers on the emitted records.
One strict labelling of the 36 sites satisfies the old edges and the extra
queries at once. It gives positive weight to every softened component. -/
@[expose] public section

namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.PartVRecords Sarkozy.Labellings

private abbrev Slot := I × Fin 2

private def strictEdge (s : Bool) (u v : Slot) : Bool :=
  edge s u.1 v.1 || (u.2 == 0 && v.2 == 1 && query s u.1 v.1)

private theorem oriented : ∀ s u v, strictEdge s u v = true → strictEdge s v u = false := by
  decide +kernel

private def strictGraph (s : Bool) : OrientedGraph Slot where
  E := univ.filter fun e => strictEdge s e.1 e.2 = true
  loopless u h := Bool.false_ne_true ((oriented s u u (mem_filter.mp h).2).symm.trans (mem_filter.mp h).2)
  oriented u v h h' := Bool.false_ne_true ((oriented s u v (mem_filter.mp h).2).symm.trans (mem_filter.mp h').2)

private theorem strict_mem (s : Bool) (u v : Slot) :
    (u,v) ∈ (strictGraph s).E ↔ strictEdge s u v = true := by simp [strictGraph]

private theorem degree_check : ∀ s u,
    (univ.filter fun v => strictEdge s u v = true ∨ strictEdge s v u = true).card ≤ 20 := by
  decide +kernel

private theorem strict_degree (s : Bool) (u : Slot) : nbrCount (strictGraph s) univ u ≤ 20 := by
  unfold nbrCount
  simp_rw [strict_mem]
  simpa only [or_comm] using degree_check s u

variable {p : ℕ} [Fact p.Prime]

private theorem strict_nonempty (s : Bool) (hp : P3 ≤ p) (w : WeilBound (ZMod p)) :
    (injLabellings (ZMod p) (strictGraph s)).Nonempty := by
  apply injLabellings_nonempty_of_degree w _ (strict_degree s)
  apply threshold_twenty _ (Nat.cast_nonneg _) _
  · rw [ZMod.card]
    exact_mod_cast (le_trans (by decide : 81*10^12 ≤ P3) hp)
  · norm_num [Slot, I, Fintype.card_prod]

private theorem half_feasible {s : Bool} {y : Slot → ZMod p}
    (hy : Feasible (ZMod p) (strictGraph s) univ y) (k : Fin 2) :
    (fun i => y (i,k)) ∈ injLabellings (ZMod p) (halfGraph s) := by
  rw [mem_injLabellings_iff_feasible]
  refine ⟨fun i _ j _ h => congrArg Prod.fst (hy.1 (i,k) (mem_univ _) (j,k) (mem_univ _) h), ?_⟩
  rintro ⟨i,j⟩ hij _ _
  have old : edge s i j = true := (mem_twoLayerEdges _ _ _).mp ((half_edges s i j).mp hij)
  exact hy.2 ((i,k),(j,k)) ((strict_mem ..).mpr (by simp [strictEdge,old])) (mem_univ _) (mem_univ _)

/-- The actual rational component in the dense matrix comparison, before normalization. -/
def component (v : Fin 3) (a : Fin 4) (i j : I) : ℚ :=
  softened (isRL v) (beta v a) (transposeBeta v) i j

private theorem component_facts (v : Fin 3) (a : Fin 4) (i j : I) :
    (-1 ≤ component v a i j ∧ component v a i j ≤ 1) ∧
    (0 < component v a i j → strictEdge (isRL v) (i,0) (j,1) = true) ∧
    (component v a i j < 0 → strictEdge (isRL v) (j,1) (i,0) = true) := by
  revert v a i j
  decide +kernel

theorem component_nonneg (v : Fin 3) (a : Fin 4) (x y : I → ZMod p) :
    0 ≤ Hdense (fun i j => (component v a i j : ℝ)) x y :=
  Hdense_nonneg (fun i j => by exact_mod_cast (component_facts v a i j).1) x y

/-- Any nonzero component satisfies each required directed edge, including
the twelve-query support used for the EL law. -/
theorem component_support (v : Fin 3) (a : Fin 4) {x y : I → ZMod p} (i j : I)
    (hq : query (isRL v) i j = true)
    (h : Hdense (fun u z => (component v a u z : ℝ)) x y ≠ 0) :
    quadraticChar (ZMod p) (y j-x i) = 1 :=
  Hdense_support h (by simp [component,softened,hq])

private theorem strict_one_le {v : Fin 3} (a : Fin 4) {y : Slot → ZMod p}
    (hy : Feasible (ZMod p) (strictGraph (isRL v)) univ y) (hp3 : p%4=3) :
    1 ≤ Hdense (fun i j => (component v a i j : ℝ)) (fun i => y (i,0)) (fun j => y (j,1)) := by
  have dis (i j : I) : y (i,0) ≠ y (j,1) := fun h =>
    Fin.zero_ne_one (congrArg Prod.snd (hy.1 (i,0) (mem_univ _) (j,1) (mem_univ _) h))
  rw [Hdense,ite_eq_left dis,one_mul]
  apply one_le_prod₀ fun i _ => one_le_prod₀ fun j _ => ?_
  rcases lt_trichotomy (component v a i j) 0 with neg | zero | pos
  · have rev := hy.2 ((j,1),(i,0)) ((strict_mem ..).mpr ((component_facts ..).2.2 neg)) (mem_univ _) (mem_univ _)
    have flip := TraceMixing.chi_swap (F:=ZMod p) (by simpa only [ZMod.card] using hp3) (y (j,1)) (y (i,0))
    change quadraticChar (ZMod p) (y (i,0) - y (j,1)) = 1 at rev
    rw [rev] at flip
    rw [flip]
    have : (component v a i j : ℝ) < 0 := by exact_mod_cast neg
    push_cast
    linarith
  · simp [zero]
  · have ch := hy.2 ((i,0),(j,1)) ((strict_mem ..).mpr ((component_facts ..).2.1 pos)) (mem_univ _) (mem_univ _)
    change quadraticChar (ZMod p) (y (j,1)-y (i,0)) = 1 at ch
    rw [ch]
    have : (0:ℝ) < component v a i j := by exact_mod_cast pos
    push_cast
    linarith

/-- A physical component has 18 rows and 18 columns. Each character factor
lies between zero and two. -/
theorem component_upper (v : Fin 3) (a : Fin 4) (x y : I → ZMod p) :
    Hdense (fun i j => (component v a i j : ℝ)) x y ≤ 2^324 := by
  let f (i j : I) : ℝ := 1 + (component v a i j : ℝ) * (quadraticChar (ZMod p) (y j-x i) : ℤ)
  have factors (i j) : 0 ≤ f i j ∧ f i j ≤ 2 := by
    have hc : (-1:ℝ) ≤ component v a i j ∧ (component v a i j : ℝ) ≤ 1 := by
      exact_mod_cast (component_facts v a i j).1
    by_cases eq : y j-x i=0
    · simp [f,eq]
    · dsimp only [f]
      rcases quadraticChar_dichotomy eq with h | h <;> rw [h] <;> push_cast <;> constructor <;> linarith
  have row (i) : ∏ j, f i j ≤ 2^18 := calc
    _ ≤ ∏ _ : I, (2:ℝ) := prod_le_prod₀ (fun j _ => (factors i j).1) (fun j _ => (factors i j).2)
    _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]
  have full : ∏ i, ∏ j, f i j ≤ (2^18)^18 := calc
    _ ≤ ∏ _ : I, (2:ℝ)^18 := prod_le_prod₀ (fun i _ => prod_nonneg fun j _ => (factors i j).1) (fun i _ => row i)
    _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]
  rw [← pow_mul] at full
  change (if ∀ i j, x i ≠ y j then (1:ℝ) else 0) * (∏ i, ∏ j, f i j) ≤ _
  split <;> simp_all only [one_mul,zero_mul]
  positivity

private theorem pinned_feasible (s : Bool) (k : Fin 2) {x : I → ZMod p}
    (hx : x ∈ injLabellings (ZMod p) (halfGraph s)) :
    Feasible (ZMod p) (strictGraph s) (univ.filter fun t : Slot => t.2 = k) (fun t => x t.1) := by
  have hf := (mem_injLabellings_iff_feasible _ _).mp hx
  constructor
  · rintro ⟨i,ki⟩ hi ⟨j,kj⟩ hj eq
    exact Prod.ext (hf.1 i (mem_univ _) j (mem_univ _) eq)
      ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  · rintro ⟨⟨i,ki⟩,j,kj⟩ he hi hj
    obtain rfl : ki = k := (mem_filter.mp hi).2
    obtain rfl : kj = ki := (mem_filter.mp hj).2
    have h := (strict_mem ..).mp he
    have old : edge s i j = true := by
      by_cases h0 : kj = 0
      · subst kj
        simpa [strictEdge] using h
      · simpa [strictEdge, h0] using h
    exact hf.2 (i,j) ((half_edges ..).mpr ((mem_twoLayerEdges ..).mpr old)) (mem_univ _) (mem_univ _)

private theorem step_at_upper {q : ℝ} (hq : (P3 : ℝ) ≤ q) {t : ℕ} (ht : t ≤ 20) :
    q / 2^22 ≤ stepLower q 36 t := by
  have h13 : (13000000 : ℝ)^2 ≤ q := le_trans (by norm_num [P3]) hq
  have hq0 : 0 ≤ q := le_trans (sq_nonneg _) h13
  have hs : (13000000 : ℝ) ≤ √q := (Real.le_sqrt (by norm_num) hq0).mpr h13
  have sq := Real.mul_self_sqrt hq0
  have hA := mul_le_mul_of_nonneg_right (gradedA_le_twenty ht) (Real.sqrt_nonneg q)
  have hB := gradedB_le_twenty ht
  have hpow : (2 : ℝ)^t ≤ 1048576 := le_trans (pow_le_pow_right₀ (by norm_num) ht) (by norm_num)
  have toll := mul_le_mul_of_nonneg_left hpow (show 0 ≤ q / 2^22 by positivity)
  have sqlo := mul_nonneg (Real.sqrt_nonneg q) (sub_nonneg.mpr hs)
  refine le_trans ?_ (le_max_right _ _)
  apply (le_div_iff₀ (by positivity)).mpr
  unfold softError
  nlinarith

private theorem lower_product (s : Bool) {q : ℝ} (hq : (P3 : ℝ) ≤ q) (l : List Slot) (A : Finset Slot) :
    (q / 2^22)^l.length ≤ lowerProd (strictGraph s) q 36 A l := by
  have hq0 : 0 ≤ q := (Nat.cast_nonneg P3).trans hq
  induction l generalizing A with
  | nil => simp [lowerProd]
  | cons v l ih =>
    rw [List.length_cons,pow_succ',lowerProd]
    exact mul_le_mul (step_at_upper hq ((nbrCount_le_univ _ _ _).trans (strict_degree s v)))
      (ih _) (by positivity) (le_max_left _ _)

private def otherHalf (k : Fin 2) : Fin 2 := 1-k

/-- For every prescribed feasible half there are at least `(p / 2^22)^18` distinct
opposite halves whose raw character product is at least one, in either order. -/
theorem component_completions (v : Fin 3) (a : Fin 4) (k : Fin 2) (hp : P3 ≤ p) (hp3 : p%4=3)
    (w : WeilBound (ZMod p)) {x : I → ZMod p}
    (hx : x ∈ injLabellings (ZMod p) (halfGraph (isRL v))) :
    ∃ S : Finset (I → ZMod p), ((p : ℝ)/2^22)^18 ≤ S.card ∧ ∀ z ∈ S,
      z ∈ injLabellings (ZMod p) (halfGraph (isRL v)) ∧
      1 ≤ (if k=0 then Hdense (fun i j => (component v a i j : ℝ)) x z
                  else Hdense (fun i j => (component v a i j : ℝ)) z x) := by
  classical
  let A := univ.filter fun t : Slot => t.2 = k
  let free := (univ \ A).toList
  let T := (injLabellings (ZMod p) (strictGraph (isRL v))).filter fun y => ∀ t ∈ A, y t = x t.1
  let read := fun (y : Slot → ZMod p) i => y (i,otherHalf k)
  have nk : ∀ j : Fin 2, j = k ∨ j = otherHalf k := by revert k; decide
  have pin {y} (hy : y ∈ T) (i : I) : y (i,k) = x i := (mem_filter.mp hy).2 (i,k) (by simp [A])
  have unique : Set.InjOn read (T : Set (Slot → ZMod p)) := by
    intro y hy z hz eq
    funext u
    rcases u with ⟨i,j⟩
    rcases nk j with rfl | rfl
    · exact (pin hy i).trans (pin hz i).symm
    · exact congrFun eq i
  refine ⟨T.image read, ?_, ?_⟩
  · rw [card_image_of_injOn unique]
    have len : free.length = 18 := by
      change (univ \ (univ.filter fun t : Slot => t.2=k)).toList.length = 18
      rw [length_toList]
      exact (by decide +kernel : ∀ j : Fin 2, (univ \ (univ.filter fun t : Slot => t.2=j)).card = 18) k
    have lo := (extCount_bounds w (strictGraph (isRL v)) (n := 36) (by norm_num [Slot,I,Fintype.card_prod])
      free A (fun t => x t.1) (nodup_toList _)
      (fun t => by by_cases h : t∈A; exact Or.inl h; exact Or.inr (by simp [free,h]))
      (fun t ht => (mem_sdiff.mp (mem_toList.mp ht)).2) (pinned_feasible _ k hx)).1
    rw [ZMod.card] at lo
    have bound := lower_product (isRL v) (q := (p : ℝ)) (by exact_mod_cast hp) free A
    rw [len] at bound
    exact bound.trans lo
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    have hf := (mem_injLabellings_iff_feasible _ _).mp (mem_filter.mp hy).1
    refine ⟨half_feasible hf _, ?_⟩
    have weight := strict_one_le a hf hp3
    have fixed := funext (pin hy)
    fin_cases k
    · change 1 ≤ Hdense _ x (fun i => y (i,1))
      rw [←fixed]
      exact weight
    · change 1 ≤ Hdense _ (fun i => y (i,0)) x
      rw [←fixed]
      exact weight

/-- Any feasible prescribed left or right half of the physical dense merge extends
to a pair with positive component weight. The extension is simultaneous on all
eighteen prescribed labels, including labels outside the observed twelve sites. -/
theorem component_extension (v : Fin 3) (a : Fin 4) (k : Fin 2) (hp : P3 ≤ p) (hp3 : p%4=3)
    (w : WeilBound (ZMod p)) {x : I → ZMod p}
    (hx : x ∈ injLabellings (ZMod p) (halfGraph (isRL v))) :
    ∃ y : Fin 2 → I → ZMod p, y k = x ∧
      (∀ j, y j ∈ injLabellings (ZMod p) (halfGraph (isRL v))) ∧
      0 < Hdense (fun i j => (component v a i j : ℝ)) (y 0) (y 1) := by
  have threshold := threshold_twenty (q := (Fintype.card (ZMod p) : ℝ))
    (n := (Fintype.card Slot : ℝ)) (by rw [ZMod.card]; exact_mod_cast (le_trans (by decide : 81*10^12 ≤ P3) hp))
    (Nat.cast_nonneg _) (by norm_num [Slot, I, Fintype.card_prod])
  obtain ⟨y, hy, pinned⟩ := exists_extension w _ (strict_degree (isRL v)) threshold (pinned_feasible _ k hx)
  have hf := (mem_injLabellings_iff_feasible _ _).mp hy
  refine ⟨fun j i => y (i,j), funext fun i => pinned (i,k) (by simp), half_feasible hf, (zero_lt_one.trans_le (strict_one_le a hf hp3))⟩

/-- Strict positivity on the actual physical half law for every mixture
component, uniformly from the first upper prime onward. -/
theorem component_normalizer_pos (v : Fin 3) (a : Fin 4) (hp : P3 ≤ p) (hp3 : p%4=3)
    (w : WeilBound (ZMod p)) (hn : (injLabellings (ZMod p) (G (isRL v))).Nonempty) :
    0 < Zdense (halfLaw hn) (fun i j => (component v a i j : ℝ)) := by
  obtain ⟨y,hy⟩ := strict_nonempty (isRL v) hp w
  have feasible := (mem_injLabellings_iff_feasible _ _).mp hy
  have hw (k : Fin 2) : 0 < (halfLaw hn).weight (fun i => y (i,k)) := by
    change 0 < (if _ ∈ injLabellings (ZMod p) (halfGraph _) then 1/(_ : ℝ) else 0)
    rw [ite_eq_left (half_feasible feasible k)]
    exact one_div_pos.mpr (Nat.cast_pos.mpr (card_pos.mpr (chart_nonempty hn)))
  have nonneg (x z : I → ZMod p) : 0 ≤ (halfLaw hn).weight x * (halfLaw hn).weight z *
      Hdense (fun i j => (component v a i j : ℝ)) x z :=
    mul_nonneg (mul_nonneg ((halfLaw hn).nonneg _) ((halfLaw hn).nonneg _))
      (component_nonneg v a x z)
  apply sum_pos' (fun x _ => sum_nonneg fun z _ => nonneg x z)
  refine ⟨fun i => y (i,0),mem_univ _,sum_pos' (fun z _ => nonneg _ z) ?_⟩
  exact ⟨fun i => y (i,1),mem_univ _,mul_pos (mul_pos (hw 0) (hw 1)) (zero_lt_one.trans_le (strict_one_le a feasible hp3))⟩

end Sarkozy.RecordInduction.UpperRepair.DenseMerge
