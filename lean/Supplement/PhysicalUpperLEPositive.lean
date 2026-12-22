module

public import Supplement.PhysicalUpperLEConstruction
public import Sarkozy.PartVLaws.Labellable
public import Sarkozy.TraceMixing.Paley

/-! Positivity of all four LE soft normalizers. One strict labeling of the
original graph with the missing query edge added witnesses every component. -/

@[expose] public section

namespace Sarkozy.RecordInduction.UpperRepair.LE
open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.PartVRecords Sarkozy.Labellings

abbrev Vertex := ZMod 6 × Fin 3 × Fin 2

def onLayer (u : Obj) (k : Fin 2) : Vertex := (u.1,u.2,k)

/-- Keep every old edge. Also require the three projected forward edges. -/
def hardEdge (φ : Pattern) (u v : Vertex) : Bool :=
  twoLayerEdge typeL typeE u v || (u.2.2 == 0 && v.2.2 == 1 &&
    decide (((u.1,u.2.1),(v.1,v.2.1)) ∈ required φ))

private theorem hard_oriented : ∀ φ u v, hardEdge φ u v = true → hardEdge φ v u = false := by
  unfold hardEdge twoLayerEdge typeL typeE
  decide +kernel

def hardGraph (φ : Pattern) : OrientedGraph Vertex where
  E := univ.filter fun e => hardEdge φ e.1 e.2 = true
  loopless u := by
    simp only [mem_filter, mem_univ,true_and]
    intro h
    exact Bool.false_ne_true ((hard_oriented φ u u h).symm.trans h)
  oriented u v := by
    simp only [mem_filter,mem_univ,true_and]
    intro h
    simp [hard_oriented φ u v h]

theorem hardGraph_mem (φ : Pattern) (u v : Vertex) :
    (u,v) ∈ (hardGraph φ).E ↔ hardEdge φ u v = true := by simp [hardGraph]

private theorem hard_degree_check : ∀ φ v,
    (univ.filter fun u => hardEdge φ u v = true ∨ hardEdge φ v u = true).card ≤ 9 := by
  unfold hardEdge twoLayerEdge typeL typeE
  decide +kernel

theorem hard_degree (φ : Pattern) (v : Vertex) : nbrCount (hardGraph φ) univ v ≤ 9 := by
  unfold nbrCount
  simp_rw [hardGraph_mem]
  exact hard_degree_check φ v

variable {p : ℕ} [Fact p.Prime]

theorem hard_nonempty (hW : WeilBound (ZMod p)) (hp : (81*10^12 : ℝ) ≤ p) (φ : Pattern) :
    (injLabellings (ZMod p) (hardGraph φ)).Nonempty := by
  apply injLabellings_nonempty_of_degree hW _ (fun v => (hard_degree φ v).trans (show 9 ≤ 20 by decide))
  apply threshold_twenty (by simpa only [ZMod.card] using hp) (Nat.cast_nonneg _)
  exact card_fieldVertices_le .L .E (by simp)

private theorem hard_old (φ : Pattern) (u v : Vertex) (h : twoLayerEdge typeL typeE u v = true) :
    (u,v) ∈ (hardGraph φ).E := by simp [hardGraph_mem,hardEdge,h]

private theorem hard_query (φ : Pattern) {a b : Obj} (h : (a,b) ∈ required φ) :
    (onLayer a 0,onLayer b 1) ∈ (hardGraph φ).E := by simp [hardGraph_mem,hardEdge,onLayer,h]

private theorem half_feasible {φ : Pattern} {y : Labels p}
    (hy : Feasible (ZMod p) (hardGraph φ) univ y) (k : Fin 2) :
    half y k ∈ injLabellings (ZMod p) graph := by
  rw [mem_injLabellings_iff_feasible]
  constructor
  · rintro ⟨a,b,l⟩ _ ⟨a',b',l'⟩ _ he
    have h := hy.1 (a,b,k) (mem_univ _) (a',b',k) (mem_univ _) he
    simpa only [Prod.mk.injEq,and_true,Subsingleton.elim l l',and_self] using h
  · intro e he _ _
    have hh := (mem_twoLayerEdges typeL typeE _).mp he
    exact hy.2 ((e.1.1,e.1.2.1,k),(e.2.1,e.2.2.1,k)) (hard_old φ _ _ hh) (mem_univ _) (mem_univ _)

private theorem required_of_edges (φ : Pattern) {a b : Fin 18} (h : (a,b) ∈ edges φ) :
    (chart.symm a,chart.symm b) ∈ required φ := by
  obtain ⟨⟨i,j⟩,hj,he⟩ := mem_image.mp h
  change (chart i, chart j) = (a,b) at he
  cases he
  simpa only [chart.symm_apply_apply] using hj

private theorem soft_factor_pos {φ : Pattern} {y : Labels p} (hy : Feasible (ZMod p) (hardGraph φ) univ y)
    (hp3 : p%4=3) (j : Fin 4) (a b : Fin 18) :
    0 < 1 + softened φ j a b * ((quadraticChar (ZMod p) (coords (half y 1) b - coords (half y 0) a) : ℤ) : ℝ) := by
  let x := onLayer (chart.symm a) 0
  let z := onLayer (chart.symm b) 1
  have chr (hc : (x,z) ∈ (hardGraph φ).E) : quadraticChar (ZMod p) (y z - y x) = 1 :=
    hy.2 (x,z) hc (mem_univ _) (mem_univ _)
  have rev (hc : oldEdge (chart.symm b) (chart.symm a) = true) : quadraticChar (ZMod p) (y z - y x) = -1 := by
    have hh := hy.2 (z,x) (hard_old φ z x hc) (mem_univ _) (mem_univ _)
    have hs := TraceMixing.chi_swap (F:=ZMod p) (by simpa only [ZMod.card] using hp3) (y z) (y x)
    simpa only [hh] using hs
  change 0 < 1 + soften matrix (edges φ) (beta j:ℝ) 1 a b * ((quadraticChar (ZMod p) (y z - y x) : ℤ) : ℝ)
  by_cases h : (a,b) ∈ edges φ
  · rw [soften_req _ _ _ _ h,chr (hard_query φ (required_of_edges φ h))]; norm_num
  · have hb : (0:ℝ) ≤ beta j := by exact_mod_cast (beta_range j).1
    have hs (v : ℝ) (hm : matrix a b=v) (hp : 0 ≤ v*((quadraticChar (ZMod p) (y z - y x) : ℤ) : ℝ)) :
        0 < 1 + soften matrix (edges φ) (beta j:ℝ) 1 a b * ((quadraticChar (ZMod p) (y z - y x) : ℤ) : ℝ) := by
      unfold soften
      rw [ite_eq_right h,hm]
      split_ifs <;> first | positivity | nlinarith [mul_nonneg hb hp]
    by_cases h1 : oldEdge (chart.symm a) (chart.symm b) = true
    · exact hs 1 (by simp [matrix,h1]) (by rw [chr (hard_old φ x z h1)]; norm_num)
    · by_cases h2 : oldEdge (chart.symm b) (chart.symm a) = true
      · exact hs (-1) (by simp [matrix,h1,h2]) (by rw [rev h2]; norm_num)
      · exact hs 0 (by simp [matrix,h1,h2]) (by simp)

/-- Each softened factor is positive on the same collision-free labeling. -/
theorem hard_kernel_pos {φ : Pattern} {y : Labels p} (hy : Feasible (ZMod p) (hardGraph φ) univ y)
    (hp3 : p%4=3) (j : Fin 4) :
    0 < Hdense (softened φ j) (coords (half y 0)) (coords (half y 1)) := by
  have hne : ∀ i k : Fin 18, coords (half y 0) i ≠ coords (half y 1) k := by
    intro i k he
    have h := hy.1 (onLayer (chart.symm i) 0) (mem_univ _) (onLayer (chart.symm k) 1) (mem_univ _) he
    exact (by decide : (0:Fin 2) ≠ 1) (congrArg (fun v : Vertex => v.2.2) h)
  unfold Hdense
  rw [ite_eq_left hne,one_mul]
  exact prod_pos fun a _ => prod_pos fun b _ => soft_factor_pos hy hp3 j a b

/-- For each LE pattern all four normalizing constants are strictly positive
at the upper primes, solely from the Weil labeling theorem. -/
theorem normalizer_pos (hW : WeilBound (ZMod p)) (hp : (81*10^12 : ℝ) ≤ p) (hp3 : p%4=3)
    (hne : (injLabellings (ZMod p) graph).Nonempty) (φ : Pattern) (j : Fin 4) :
    0 < normalizer hne φ j := by
  obtain ⟨y,hy⟩ := hard_nonempty hW hp φ
  have hf := (mem_injLabellings_iff_feasible _ _).mp hy
  let μ := graphLaw graph hne
  let M := μ.map coords
  have hw (k : Fin 2) : 0 < M.weight (coords (half y k)) := by
    change 0 < ∑ x, if coords x = coords (half y k) then μ.weight x else 0
    refine sum_pos' (fun x _ => by split_ifs <;> first | exact μ.nonneg x | exact le_rfl) ⟨half y k,mem_univ _,?_⟩
    rw [ite_eq_left rfl]
    change 0 < (if half y k ∈ injLabellings (ZMod p) graph then 1/((injLabellings (ZMod p) graph).card:ℝ) else 0)
    rw [ite_eq_left (half_feasible hf k)]
    exact one_div_pos.mpr (Nat.cast_pos.mpr (card_pos.mpr hne))
  have hh (x z : Vec p) := Hdense_nonneg (softened_range φ j) x z
  change 0 < ∑ x, ∑ z, M.weight x * M.weight z * Hdense (softened φ j) x z
  have ht (x z : Vec p) := mul_nonneg (mul_nonneg (M.nonneg x) (M.nonneg z)) (hh x z)
  exact sum_pos' (fun x _ => sum_nonneg fun z _ => ht x z)
    ⟨coords (half y 0),mem_univ _,sum_pos' (fun z _ => ht _ z)
      ⟨coords (half y 1),mem_univ _,mul_pos (mul_pos (hw 0) (hw 1)) (hard_kernel_pos hf hp3 j)⟩⟩

/-- The uniform lower cutoff needed here is already below the first physical
upper dyadic band. -/
theorem normalizer_pos_of_upper (hW : Target.Weil) (hp : 2^47 ≤ p) (hp3 : p%4=3)
    (hne : (injLabellings (ZMod p) graph).Nonempty) (φ : Pattern) (j : Fin 4) :
    0 < normalizer hne φ j := by
  apply normalizer_pos (weilBound_of_target hW p (by omega)) _ hp3
  exact_mod_cast (show 81*10^12 ≤ p from (by decide : 81*10^12 ≤ 2^47).trans hp)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {pr : ι → ℕ} [∀ i, Fact (pr i).Prime]
  {hne : UpperNonempty pr} {φ : Pattern}

/-- At the physical upper primes only the density, correlation and numerical
gates on the uncorrected kernels have to be supplied to the repair. -/
noncomputable def PrimeRepairEstimates.of_upper (hW : Target.Weil) (hp : ∀ i, 2^47 ≤ pr i)
    (hp3 : ∀ i, pr i%4=3)
    (h : ∀ i j, InvariantEstimates (rawPair (hne.one .L .E i) φ j
      (normalizer_pos_of_upper hW (hp i) (hp3 i) _ φ j)) (oldMarginal hne i)) :
    PrimeRepairEstimates hne φ where
  normalizer_pos i j := normalizer_pos_of_upper hW (hp i) (hp3 i) _ φ j
  estimates := h

end Sarkozy.RecordInduction.UpperRepair.LE
