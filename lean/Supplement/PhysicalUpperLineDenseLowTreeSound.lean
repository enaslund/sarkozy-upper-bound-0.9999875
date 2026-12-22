module

public import Supplement.PhysicalUpperLineDenseLowLeaf
public import Sarkozy.PositiveRoots.Layer

/-! Every checked tree prices the full sum of its nonstar extensions. Its two
children are disjoint and exhaustive, including when a coefficient is negative. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.Forest
open Finset Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.Labellings Sarkozy.SpectralC Sarkozy.SpectralD.StarMatrix
open Sarkozy.Recentering Sarkozy.Cuts

def family (M P A : Finset Edge) := (cls M P A).filter IsNonstar

private theorem extend_nonstar {S T : Finset Edge} (hs : IsNonstar S) (ht : S⊆T) : IsNonstar T := by
  obtain ⟨e,he,f,hf,hd⟩ := isNonstar_iff.mp hs
  exact isNonstar_iff.mpr ⟨e,ht he,f,ht hf,hd⟩

private theorem full_leaf {M P A : Finset Edge} {v : Fin 2 → Edge} (hw : IsWitness M P A v) :
    family M P A=cls M P A := by
  apply filter_eq_self.mpr
  intro S hS
  apply extend_nonstar _ (mem_cls.mp hS).1
  exact isNonstar_iff.mpr ⟨v 0,hw.mem 0,v 1,hw.mem 1,
    fun h => Fin.zero_ne_one (hw.injective_fst h),fun h => Fin.zero_ne_one (hw.injective_snd h)⟩

private theorem empty_leaf {M P A : Finset Edge} (h : ¬IsNonstar (M \ A)) :
    family M P A=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro S hs
  exact h (extend_nonstar (mem_filter.mp hs).2 (mem_cls.mp (mem_filter.mp hs).1).2)

variable {p : ℕ} [Fact p.Prime] {k : Bool}
variable (hn : (injLabellings (ZMod p) (G k)).Nonempty)

theorem Tree.sound (hp : 2^47≤p) (w : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (D : Insertion.Coeff) (dd : ∀ i j,|D i j|≤1) (M : Finset Edge) (str : Shape M)
    (loops : ∀ e∈M,e.1≠e.2) (t : Tree) (P A : Finset Edge) (hc : IsClassDatum M (P,A))
    (ht : t.check (halfGraph k).E M P A=true) (f g : (I → ZMod p) → ℝ) :
    |kernelForm (halfLaw hn) (halfLaw hn)
      (fun x y => ∑ S ∈ family M P A,expTerm (fun i j => (D i j:ℝ)) S x y) f g| ≤
      (21/20*(t.price:ℝ)/p)*nrm (halfLaw hn) f*nrm (halfLaw hn) g := by
  induction t generalizing P A with
  | star =>
    simp only [Tree.check,decide_eq_true_eq] at ht
    simp [empty_leaf ht,Tree.price,kernelForm_apply,FiniteLaw.expect]
  | leaf e e' lx lz q =>
    simp only [Tree.check,Bool.and_eq_true,decide_eq_true_eq] at ht
    have hw := witness_of_check ht.1.1
    rw [full_leaf hw]
    exact leaf_form hn hp w h4 D dd M str loops P A hc _ hw _ _ (cover_of_check ht.1.2) q ht.2 f g
  | fork e l r il ir =>
    simp only [Tree.check,Bool.and_eq_true,decide_eq_true_eq] at ht
    obtain ⟨⟨free,hl⟩,hr⟩ := ht
    obtain ⟨cr,cl⟩ := hc.children free
    have left := il _ _ cl hl
    have right := ir _ _ cr hr
    have splitFamily : family M P A=family M P (insert e A) ∪ family M (insert e P) A := by
      unfold family
      rw [←filter_union,union_comm,cls_children_union]
    have dis : Disjoint (family M P (insert e A)) (family M (insert e P) A) :=
      (cls_children_disjoint M P A e).symm.mono (filter_subset ..) (filter_subset ..)
    change |kernelForm _ _ (fun x y => ∑ S ∈ family M P A,_) f g|≤_
    simp only [splitFamily,sum_union dis,PositiveRoots.Layer.kernelForm_add_kernel]
    apply (abs_add_le ..).trans ((add_le_add left right).trans_eq ?_)
    simp only [Tree.price,Nat.cast_add]
    ring
end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.Forest
