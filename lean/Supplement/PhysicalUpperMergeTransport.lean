module

public import Supplement.PhysicalUpperMergeForms
public import Supplement.PhysicalUpperNine
public import Sarkozy.F7Repair.Law

/-! Transfer a full comparison bound to another emission on the same two
field graphs. Separate half permutations are allowed when together they
preserve the entire old graph. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Rename
open Finset Sarkozy.PartV Sarkozy.Labellings Sarkozy.UpperComparison Sarkozy.Recentering Sarkozy.Structured
open Sarkozy.PartVLaws Sarkozy.F7Repair

abbrev Sites (a b : FType) := a.Obj × b.Obj
abbrev Vertices (a b : FType) (L : Type) := a.Obj × b.Obj × L

def onLayers {a b : FType} {L : Type} (e : L → Equiv.Perm (Sites a b)) : Equiv.Perm (Vertices a b L) where
  toFun v := ((e v.2.2 (v.1,v.2.1)).1,(e v.2.2 (v.1,v.2.1)).2,v.2.2)
  invFun v := (((e v.2.2).symm (v.1,v.2.1)).1,((e v.2.2).symm (v.1,v.2.1)).2,v.2.2)
  left_inv v := by rcases v with ⟨x,y,l⟩;simp
  right_inv v := by rcases v with ⟨x,y,l⟩;simp

variable {ι : Type} [Fintype ι] [DecidableEq ι] (pr : ι → ℕ) [∀ i,Fact (pr i).Prime]
variable (hne : UpperNonempty pr) {a b : FType}

noncomputable abbrev original (a b : FType) := blockGraphLaw pr (fieldGraph a b (Fin 2)) (hne.two a b)
abbrev test (a b : FType) := (Sites a b → BlockLabel pr) → ℝ
noncomputable abbrev eval (P : FiniteLaw (Vertices a b (Fin 2) → BlockLabel pr)) (f g : test pr a b) :=
  P.expect fun z => f (layerOf z 0)*g (layerOf z 1)
noncomputable abbrev change (P : FiniteLaw (Vertices a b (Fin 2) → BlockLabel pr)) (f g : test pr a b) :=
  eval pr P f g-eval pr (original pr hne a b) f g
noncomputable abbrev norm (f : test pr a b) :=
  √((original pr hne a b).expect (fun z => f (layerOf z 0)*f (layerOf z 0)))

theorem old_norm (t : PType × PType) (f : test pr t.1.field t.2.field) :
    norm pr hne f=mnrm (recHalf pr hne t) (recU pr hne t) f := by
  change √((recOld pr hne t).expect _) = _
  rw [half_density_eq _ _ (upper_layersSupported pr hne _ _)]
  exact Real.sqrt_sq (Real.sqrt_nonneg _)

theorem old_change (t : PType × PType) (P : FiniteLaw (Vertices t.1.field t.2.field (Fin 2) → BlockLabel pr))
    (hp : LayersSupported P (recHalf pr hne t)) (f g : test pr t.1.field t.2.field) :
    change pr hne P f g=recChangeForm pr hne t P f g := by
  change P.expect _-(recOld pr hne t).expect _=_
  rw [pair_density_eq _ _ hp,pair_density_eq _ _ (upper_layersSupported pr hne _ _)]
  unfold recChangeForm centredForm
  ring

structure FieldLaw (a b : FType) where
  law : FiniteLaw (Vertices a b (Fin 2) → BlockLabel pr)
  support : LayersSupported law (halfLaw pr hne a b)
  translate : ∀ (c : BlockLabel pr) y, law.weight (fun v => y v+c)=law.weight y

def ofLayer {t φ} (D : LayerLaw pr hne t φ) : FieldLaw pr hne t.1.field t.2.field :=
  ⟨D.law,D.support,D.translate⟩

variable (D : FieldLaw pr hne a b) (e : Fin 2 → Equiv.Perm (Sites a b))

abbrev permute (q : Equiv.Perm (Sites a b)) (f : test pr a b) : test pr a b :=
  fun x => f (x ∘ q)

private theorem invariant_half (q : Equiv.Perm (Sites a b))
    (hq : IsAutomorphism (fieldGraph a b (Fin 1)) (onLayers (fun _ => q))) (x : Sites a b → BlockLabel pr) :
    (halfLaw pr hne a b).weight (x ∘ q)=(halfLaw pr hne a b).weight x := by
  let m := halfLaw pr hne a b
  have inv (f : test pr a b) : m.expect (permute pr q f)=m.expect f := by
    change ((blockGraphLaw pr _ _).map _).expect _=((blockGraphLaw pr _ _).map _).expect _
    simp only [FiniteLaw.expect_map]
    exact blockGraphLaw_expect_auto pr _ _ _ hq (fun z => f (fun v => z (v.1,v.2,0)))
  have h := inv (fun y => if y=x ∘ q then 1 else 0)
  have eq (y : Sites a b → BlockLabel pr) : y ∘ q=x ∘ q ↔ y=x :=
    ⟨fun z => funext fun v => by simpa using congrFun z (q.symm v),fun z => z ▸ rfl⟩
  simpa only [permute,eq,FiniteLaw.expect,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] using h.symm

noncomputable def FieldLaw.renamed (single : ∀ k,IsAutomorphism (fieldGraph a b (Fin 1)) (onLayers fun _ => e k)) :
    FieldLaw pr hne a b where
  law := D.law.map (fun y => y ∘ onLayers e)
  support y hy := by
    obtain ⟨x,hx,rfl⟩ := (map_weight_ne_zero _ _ _).mp hy
    have h (k : Fin 2) : (halfLaw pr hne a b).weight (layerOf (x ∘ onLayers e) k)=(halfLaw pr hne a b).weight (layerOf x k) :=
      invariant_half pr hne (e k) (single k) (layerOf x k)
    rw [h,h];exact D.support x hx
  translate c y := by
    let T : (Vertices a b (Fin 2) → BlockLabel pr) ≃ _ := Equiv.piCongrRight fun _ => Equiv.addRight c
    exact map_weight_equivariant D.law (fun y => y ∘ onLayers e) T T (fun x => D.translate c x) (fun _ => rfl) y

theorem change_renamed (single) (both : IsAutomorphism (fieldGraph a b (Fin 2)) (onLayers e)) (f g : test pr a b) :
    change pr hne (D.renamed pr hne e single).law f g=change pr hne D.law (permute pr (e 0) f) (permute pr (e 1) g) := by
  change (D.law.map _).expect _-_ = _-_
  rw [FiniteLaw.expect_map]
  apply congrArg₂ (·-·) rfl
  exact (blockGraphLaw_expect_auto pr _ _ _ both (fun z => f (layerOf z 0)*g (layerOf z 1))).symm

theorem norm_permute (q : Equiv.Perm (Sites a b))
    (h : IsAutomorphism (fieldGraph a b (Fin 2)) (onLayers (fun _ => q))) (f : test pr a b) :
    norm pr hne (permute pr q f)=norm pr hne f := by
  exact congrArg Real.sqrt (blockGraphLaw_expect_auto pr _ _ _ h (fun z => f (layerOf z 0)*f (layerOf z 0)))

end Sarkozy.RecordInduction.UpperRepair.Rename
