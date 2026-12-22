module

public import Sarkozy.PartVLaws.Labellable
public import Sarkozy.PartV.SixQuery
public import Sarkozy.UpperComparison.Ledger
public import Sarkozy.TraceMixing.Paley
public import Sarkozy.TailPrices.Assembly

/-! The two tail records retained by the six-query schedule but repaired
in the paper admit a support witness failing a specified seventh query. -/

@[expose] public section

namespace Sarkozy.RecordInduction.TailIdentification
open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.UpperComparison

abbrev Vertex := Fin 3 × ZMod 6 × Fin 2

def pattern (b : Bool) : Fin 2 × Fin 3 := if b then (1,0) else (0,1)

def record (b : Bool) : UpIdx := (true,⟨(.R,.L),(pattern b,())⟩)

def source : Slot := (5,0,0)

def target : Slot := (chamberRotation 5,chamberRotation 0,1)

def emission (b : Bool) : Slot → Vertex := upEmission (PType.R.pat (pattern b)) (PType.L.pat ())

def witnessEdge (b : Bool) (u v : Vertex) : Bool := twoLayerEdge typeE typeL u v ||
  (u == emission b target && v == emission b source)

private theorem oriented_check : ∀ b u v, witnessEdge b u v = true → witnessEdge b v u = false := by
  unfold witnessEdge twoLayerEdge typeE typeL
  decide +kernel

def witnessGraph (b : Bool) : OrientedGraph Vertex where
  E := univ.filter fun e => witnessEdge b e.1 e.2 = true
  loopless u := by
    simp only [mem_filter,mem_univ,true_and]
    intro h
    exact Bool.false_ne_true ((oriented_check b u u h).symm.trans h)
  oriented u v := by
    simp only [mem_filter,mem_univ,true_and]
    intro h
    simp [oriented_check b u v h]

private theorem degree_check : ∀ b v, (univ.filter fun u => witnessEdge b u v = true ∨ witnessEdge b v u = true).card ≤ 9 := by
  unfold witnessEdge twoLayerEdge typeE typeL
  decide +kernel

theorem witness_degree (b : Bool) (v : Vertex) : nbrCount (witnessGraph b) univ v ≤ 9 := by
  unfold nbrCount
  simpa only [witnessGraph,mem_filter,mem_univ,true_and] using degree_check b v

theorem kept (b : Bool) : upperFate (record b) = .kept := by cases b <;> decide +kernel

variable {p : ℕ} [Fact p.Prime]

/-- On a positive-mass output of each kept record, the reverse of the query
at `(u,v) = (5,0)` is a square. The forward difference has character −1.
The same output satisfies all six actual queries. -/
theorem kept_support_witness (hW : WeilBound (ZMod p)) (hp : (81*10^12 : ℝ) ≤ p) (hp3 : p%4=3)
    (hne : TailNonempty p) (b : Bool) : ∃ z : Slot → ZMod p,
      0 < (upComponent (tailFieldLaws p hne) (record b)).weight z ∧
      (∀ j, quadraticChar (ZMod p) (z (queryTarget j)-z (querySource j)) = 1) ∧
      quadraticChar (ZMod p) (z target-z source) = -1 := by
  obtain ⟨y,hy⟩ := injLabellings_nonempty_of_degree hW (witnessGraph b)
    (fun v => (witness_degree b v).trans (show 9 ≤ 20 by decide))
    (threshold_twenty (by simpa only [ZMod.card] using hp) (Nat.cast_nonneg _) (card_fieldVertices_le .E .L (by simp)))
  obtain ⟨hinj,hedge⟩ := (mem_injLabellings_iff_feasible _ _).mp hy
  have hold : y ∈ injLabellings (ZMod p) (fieldGraph .E .L (Fin 2)) := by
    rw [mem_injLabellings_iff_feasible]
    refine ⟨hinj,fun e he hx hz => hedge e ?_ hx hz⟩
    have hh := (mem_twoLayerEdges typeE typeL e).mp he
    simp [witnessGraph,witnessEdge,hh]
  have hback : quadraticChar (ZMod p) (y (emission b source)-y (emission b target)) = 1 :=
    hedge (emission b target,emission b source) (by simp [witnessGraph,witnessEdge]) (mem_univ _) (mem_univ _)
  let z := y ∘ emission b
  have hweight : 0 < (upComponent (tailFieldLaws p hne) (record b)).weight z := by
    let μ := graphLaw (fieldGraph .E .L (Fin 2)) (hne.two .E .L)
    change 0 < ∑ w, if w ∘ emission b = z then μ.weight w else 0
    refine sum_pos' (fun w _ => by split_ifs <;> first | exact μ.nonneg w | exact le_rfl) ⟨y,mem_univ _,?_⟩
    rw [ite_eq_left rfl]
    change 0 < (if y ∈ injLabellings (ZMod p) (fieldGraph .E .L (Fin 2)) then 1/(_ : ℝ) else 0)
    rw [ite_eq_left hold]
    exact one_div_pos.mpr (Nat.cast_pos.mpr (card_pos.mpr (hne.two .E .L)))
  refine ⟨z,hweight,tail_record_accepts p hne (.R,.L) (pattern b,()) ?_ hweight.ne',?_⟩
  · cases b
    · exact G01L_G10L_accept.1
    · exact G01L_G10L_accept.2.1
  · have hh := TraceMixing.chi_swap (F:=ZMod p) (by simpa only [ZMod.card] using hp3) (z target) (z source)
    change quadraticChar (ZMod p) (z source-z target) = 1 at hback
    simpa only [hback] using hh

/-- In particular the retained record law cannot equal a law supported on
all twelve manuscript queries, even if the comparison only tests six. -/
theorem kept_ne_twelve (hW : WeilBound (ZMod p)) (hp : (81*10^12 : ℝ) ≤ p) (hp3 : p%4=3)
    (hne : TailNonempty p) (b : Bool) (L : FiniteLaw (Slot → ZMod p))
    (hL : ∀ z, L.weight z ≠ 0 → quadraticChar (ZMod p) (z target - z source) = 1) :
    upComponent (tailFieldLaws p hne) (record b) ≠ L := by
  obtain ⟨z,hz,_,hf⟩ := kept_support_witness hW hp hp3 hne b
  rintro rfl
  have hh := hL z hz.ne'
  rw [hf] at hh
  norm_num at hh

open Sarkozy.TailPrices Sarkozy.PartVRecords

theorem kept_weight_pos (b : Bool) : 0 < TailPrices.tailC p (record b) := by
  unfold TailPrices.tailC retainedCoeff
  rw [kept]
  have hr := PartVRecords.tailR_pos p
  simp only [reduceCtorEq,↓reduceIte,upCoeff,record,tailWeights,tailW,PType.deg]
  positivity

/-- The witness persists after *all* records are mixed and normalized,
for every choice of changed-record replacements in the six-query construction. -/
theorem mixture_support_witness (hW : WeilBound (ZMod p)) (hp : (81*10^12 : ℝ) ≤ p)
    (hp3 : p%4=3) {hne : TailNonempty p} (R : TailRecordInputs p hne) :
    ∃ z : Slot → ZMod p, 0 < R.rest.law.weight z ∧
      (∀ j, quadraticChar (ZMod p) (z (queryTarget j)-z (querySource j)) = 1) ∧
      quadraticChar (ZMod p) (z target-z source) = -1 := by
  obtain ⟨z,hz,hq,hf⟩ := kept_support_witness hW hp hp3 hne false
  refine ⟨z,?_,hq,hf⟩
  change 0 < ((tailRootComponent p hne).weight z + R.ρRest z) / (1 + TailRecordInputs.hRest)
  rw [R.decomp z]
  apply div_pos _ (by linarith [TailRecordInputs.rest_h'_pos (p:=p)])
  refine sum_pos' (fun ρ _ => mul_nonneg (retainedCoeff_nonneg _ (tailR_nonneg p) ρ)
    ((R.comp ρ).nonneg z)) ⟨record false,mem_univ _,mul_pos (kept_weight_pos _) ?_⟩
  simpa only [TailRecordInputs.comp,compLaw,kept,reduceCtorEq,↓reduceIte] using hz

/-- The complete normalized law in the six-query implementation differs
from every law supported on all twelve queries in the paper. -/
theorem mixture_ne_twelve (hW : WeilBound (ZMod p)) (hp : (81*10^12 : ℝ) ≤ p)
    (hp3 : p%4=3) {hne : TailNonempty p} (R : TailRecordInputs p hne)
    (L : FiniteLaw (Slot → ZMod p))
    (hL : ∀ z, L.weight z ≠ 0 → quadraticChar (ZMod p) (z target-z source) = 1) :
    R.rest.law ≠ L := by
  obtain ⟨z,hz,_,hf⟩ := mixture_support_witness hW hp hp3 R
  rintro rfl
  have hh := hL z hz.ne'
  rw [hf] at hh
  norm_num at hh

/-- A product of one-slot singleton indicators witnesses failure of
domination by any constant times a twelve-query-supported law. -/
theorem mixture_product_counterexample (hW : WeilBound (ZMod p)) (hp : (81*10^12 : ℝ) ≤ p)
    (hp3 : p%4=3) {hne : TailNonempty p} (R : TailRecordInputs p hne)
    (L : FiniteLaw (Slot → ZMod p))
    (hL : ∀ z, L.weight z ≠ 0 → quadraticChar (ZMod p) (z target-z source) = 1) :
    ∃ f : Slot → ZMod p → ℝ, (∀ v x, f v x = 0 ∨ f v x = 1) ∧
      0 < R.rest.law.expect (fun z => ∏ v, f v (z v)) ∧
      L.expect (fun z => ∏ v, f v (z v)) = 0 := by
  obtain ⟨z,hz,_,hf⟩ := mixture_support_witness hW hp hp3 R
  have h0 : L.weight z = 0 := by
    by_contra hn
    have hh := hL z hn
    rw [hf] at hh
    norm_num at hh
  let f := fun (v : Slot) (x : ZMod p) => if x = z v then (1:ℝ) else 0
  have he (μ : FiniteLaw (Slot → ZMod p)) : μ.expect (fun w => ∏ v, f v (w v)) = μ.weight z := by
    rw [PartV.weight_eq_expect]
    apply FiniteLaw.expect_congr
    intro w
    simp only [f,Fintype.prod_boole,funext_iff]
  refine ⟨f,fun v x => ?_,(he _).symm ▸ hz,(he _).trans h0⟩
  unfold f
  split_ifs <;> simp

end Sarkozy.RecordInduction.TailIdentification
