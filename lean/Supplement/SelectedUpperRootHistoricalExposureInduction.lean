module

public import Supplement.SelectedUpperRootHistoricalExposureMarginal
public import Supplement.SelectedUpperRootHistoricalExposureBase

/-! The actual substochastic marginal after any subset of the ten
neighbour signs, inducting by deletion of one prescribed sign. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.Exposure
open Finset Sarkozy.Labellings Sarkozy.Spectral Sarkozy.SpectralC Sarkozy.SpectralD
open DegreeBounds

def cost (t : ℕ) : ℚ := 300+∑ n∈range t,(11/10)*(8/5)^n*25000

private theorem cost_step (t : ℕ) : (cost (t+1):ℝ)=(cost t:ℝ)+(11/10)*(8/5)^t*25000 := by
  unfold cost; rw [sum_range_succ]; push_cast; ring

variable {W : Type*} [Fintype W] [DecidableEq W] {p : ℕ} [Fact p.Prime]

theorem subset_estimate (i : I) (hp : HistoricalGrid.floor (stage i)≤p) (hw : WeilBound (ZMod p))
    (G : OrientedGraph W) (L : Finset W) (x : W→ZMod p) (k : W) (hn : Fintype.card W≤72)
    (hhost : (pinned G L x (univ.erase k)).Nonempty)
    (hdeg : ∀ j∈furtherNeighbours G L k,nbrCount G ((univ.erase k).erase j) j=19 ∧ nbrCount G (univ.erase j) j=20)
    (Φ : Finset (ZMod p)) [Nonempty Φ] (hΦ : (p:ℝ)≤1025*Φ.card)
    (T : Finset W) (hT : T⊆furtherNeighbours G L k) :
    (∀ a : Φ,fraction G L x k (univ.erase k) T a.val≤(5/8)^T.card) ∧
      l2 (FiniteLaw.uniform Φ) (fun a=>2^T.card*fraction G L x k (univ.erase k) T a.val-1) ≤ (cost T.card:ℝ)*rp p := by
  classical
  let A := univ.erase k
  let s := fun (T : Finset W) (a : Φ)=>fraction G L x k A T a.val
  let μ := FiniteLaw.uniform Φ
  have hp52 := (HistoricalGrid.floor52 (stage i)).trans hp
  have hp2 : p≠2 := by omega
  let : Nonempty (pinned G L x A) := hhost.coe_sort
  change (∀ a,s T a≤(5/8)^T.card) ∧ l2 μ (fun a=>2^T.card*s T a-1)≤(cost T.card:ℝ)*rp p
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨fun a=>?_,?_⟩
    · simpa only [card_empty,pow_zero,s] using fraction_le_one G L x k A ∅ a.val
    · have hh := base G L x k A Φ ((card_le_univ A).trans hn) hΦ
      simpa only [cost,card_empty,range_zero,sum_empty,add_zero,Rat.cast_ofNat,pow_zero,one_mul,s] using hh
  | insert j T hj ih =>
    have hnew : j∈furtherNeighbours G L k := hT (mem_insert_self _ _)
    have hsel := hnew
    simp only [furtherNeighbours,mem_filter,mem_sdiff,mem_erase,mem_univ,and_true] at hsel
    have hTk : T⊆furtherNeighbours G L k := fun v hv=>hT (mem_insert_of_mem hv)
    obtain ⟨hprob,hprev⟩ := ih hTk
    let B := A.erase j
    have hjA : j∈A := mem_erase.mpr ⟨hsel.1.1,mem_univ _⟩
    have hjB : j∉B := notMem_erase j A
    have hkB : k∉B := fun h=>notMem_erase k univ (mem_of_mem_erase h)
    have eA : insert j B=A := insert_erase hjA
    have eK : insert k B=univ.erase j := by
      ext v
      simp only [A,B,mem_insert,mem_erase,mem_univ,and_true]
      grind
    have hjK : j∉insert k B := by rw [eK]; exact notMem_erase _ _
    have hTB : T⊆B := by
      intro v hv
      have h := hTk hv
      simp only [furtherNeighbours,mem_filter,mem_sdiff] at h
      exact mem_erase.mpr ⟨fun (e:v=j)=>hj (e ▸ hv),h.1.1⟩
    have he : (pinned G L x (insert j B)).Nonempty := eA ▸ hhost
    let ν := fibreLaw G L x B j hjB hsel.1.2 he
    let g := fun (a : Φ) (z : pinned G L x B)=>previous G k B T z.val a.val
    let d := fun (z : pinned G L x B)=>vertexAdmissible G B z.val j
    let q0 := fun (a : Φ) (z : pinned G L x B)=>different (d z) a.val
    let q1 := fun (a : Φ) (z : pinned G L x B)=>signMass (d z) (edgeSign (p:=p) G k j) a.val
    have fe (z : pinned G L x B) : Feasible (ZMod p) G B z.val := ((pinned_mem G L x).mp z.property).2.1
    have hB (z : pinned G L x B) : (p:ℝ)≤560000*(d z).card :=
      base_card i hp hw G B ((card_le_univ B).trans hn) j _ (fe z) (hdeg j hnew).1
    have old (a : Φ) : s T a=ν.expect (fun z=>g a z*q0 a z) := by
      simpa only [eA,s,ν,q0,g,d] using old_fraction G L x k B T hTB j hjB hsel.1.2 he a.val
    have new (a : Φ) : s (insert j T) a=ν.expect (fun z=>g a z*q1 a z) := by
      simpa only [eA,s,ν,q1,g,d] using new_fraction G L x k B T hTB j hjB hsel.1.2 he a.val
    have hs := step μ ν (s T) (s (insert j T)) g q0 q1 (ε:=25000*rp p)
      (mul_nonneg (by norm_num) rp_nonneg) T.card old new (fun a z=>previous_cases G k B T z.val a.val)
      (fun a z=>different_lower _ (hB z) hp52 a.val)
      (fun a z hg=>sign_price i hp hw G B k j hkB hjK hsel.2 z.val (fe z) a.val
        (previous_avoids G k B T z.val a.val hg) ((card_le_univ _).trans hn) (hdeg j hnew).1 (by rw [eK]; exact (hdeg j hnew).2))
      (fun z=>fibre_paley hp2 Φ (d z) hΦ (hB z) _ (edge_sign G k j)) hprob
    rw [card_insert_of_notMem hj]
    refine ⟨hs.1,?_⟩
    have e (a : Φ) : 2^(T.card+1)*s (insert j T) a-1 =
        (2^T.card*s T a-1)+(2^(T.card+1)*s (insert j T) a-2^T.card*s T a) := by ring
    simp_rw [e]
    apply (l2_add_le μ _ _).trans
    exact (add_le_add hprev hs.2).trans_eq (by rw [cost_step]; ring)

end Sarkozy.RecordInduction.UpperPrime.RootFrame.Exposure
