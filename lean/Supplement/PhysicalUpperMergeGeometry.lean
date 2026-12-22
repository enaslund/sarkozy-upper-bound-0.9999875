module

public import Supplement.PhysicalUpperMergeTransport

/-! Explicit changes of coordinates for the degree-three merge emissions.
The kernel checks the inclusion of the two endpoints of each query as an
ordered pair, and which permutations preserve the two-layer field graph. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Rename
open Sarkozy.PartV Sarkozy.Labellings Sarkozy.UpperComparison
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

abbrev Pos := Fin 3 × Fin 3
abbrev Perm := Equiv.Perm Pos

def endAt (t : PType × PType) (φ : pattern t) (side : Bool) (j : Chamber) :=
  upEmission (t.1.pat φ.1) (t.2.pat φ.2) (if side then queryTarget j else querySource j)

def samePosition (u v : Fin 3 × Fin 3 × Fin 2) : Bool := u==v

def Matches (e : Fin 2 → Perm) (left right : Chamber → Vertices .E .E (Fin 2))
    (left' right' : Chamber → Vertices .E .E (Fin 2)) : Prop :=
  ∀ j : Chamber,∃ l : Chamber,samePosition (onLayers e (left j)) (left' l)=true ∧
    samePosition (onLayers e (right j)) (right' l)=true

def srMap (k : Fin 2) : Perm :=
  (Equiv.refl _).prodCongr (if k=0 then Equiv.refl _ else Equiv.swap 0 2)

def rsMap (φ : pattern (.R,.S)) (k : Fin 2) : Perm :=
  (if k=0 then Equiv.swap (PType.R.pat φ.1 0 : Fin 3) (0 : Fin 3) else Equiv.swap (PType.R.pat φ.1 2 : Fin 3) (1 : Fin 3)).prodCongr (Equiv.refl _)

theorem sr_queries : ∀ φ,Matches srMap (endAt (.S,.R) φ false) (endAt (.S,.R) φ true)
    (endAt (.S,.S) (0,0) false) (endAt (.S,.S) (0,0) true) := by
  dsimp only [pattern,PType.Pat,Matches]
  decide +kernel
theorem rs_queries : ∀ φ,Matches (rsMap φ) (endAt (.R,.S) φ false) (endAt (.R,.S) φ true)
    (endAt (.S,.S) (0,0) false) (endAt (.S,.S) (0,0) true) := by
  dsimp only [pattern,PType.Pat,Matches]
  decide +kernel

def drLocal : Perm where
  toFun v := (v.1,if v.1=1 then Equiv.swap (0:Fin 3) 2 v.2 else v.2)
  invFun v := (v.1,if v.1=1 then Equiv.swap (0:Fin 3) 2 v.2 else v.2)
  left_inv v := by obtain ⟨x,y⟩ := v;by_cases h : x=1 <;> simp [h]
  right_inv v := by obtain ⟨x,y⟩ := v;by_cases h : x=1 <;> simp [h]

def drMap (k : Fin 2) : Perm := if k=0 then Equiv.refl _ else (Equiv.refl _).prodCongr (Equiv.swap 0 2)

def rdMap (φ : pattern (.R,.D)) (k : Fin 2) : Perm :=
  (if k=0 then Equiv.swap (PType.R.pat φ.1 0 : Fin 3) (0 : Fin 3) else Equiv.swap (PType.R.pat φ.1 2 : Fin 3) (1 : Fin 3)).prodCongr (Equiv.refl _)

theorem dr_queries : ∀ φ : pattern (.D,.R),φ.1≠0 →
    Matches (fun _ => drLocal) (endAt (.D,.R) φ false) (endAt (.D,.R) φ true)
      (endAt (.D,.S) (φ.1,0) false) (endAt (.D,.S) (φ.1,0) true) := by
  dsimp only [pattern,PType.Pat,Matches]
  decide +kernel

def rdLocal (φ : pattern (.R,.D)) : Perm :=
  (if (PType.R.pat φ.1 0).val=1 then Equiv.swap (0:Fin 3) 1 else Equiv.refl _).prodCongr (Equiv.refl _)

theorem rd_queries : ∀ φ : pattern (.R,.D),φ.1.2≠2 →
    Matches (fun _ => rdLocal φ) (endAt (.R,.D) φ false) (endAt (.R,.D) φ true)
      (endAt (.S,.D) (0,0) false) (endAt (.S,.D) (0,0) true) := by
  dsimp only [pattern,PType.Pat,Matches]
  decide +kernel

theorem rd_shift_queries : ∀ φ : pattern (.R,.D),φ.1.2=2 →
    Matches (rdMap φ) (endAt (.R,.D) φ false) (endAt (.R,.D) φ true)
      (endAt (.S,.D) (0,0) false) (endAt (.S,.D) (0,0) true) := by
  dsimp only [pattern,PType.Pat,Matches]
  decide +kernel

theorem dr_old_edges : ∀ φ : pattern (.D,.R),φ.1=0 → ∀ j,
    twoLayerEdge typeF typeE (onLayers drMap (endAt (.D,.R) φ false j))
      (onLayers drMap (endAt (.D,.R) φ true j))=true := by decide +kernel

theorem ds_changes : ∀ i : Fin 3,i≠0 → upperFate (ordinary (.D,.S) (i,0))=.changed := by decide +kernel
theorem sd_changes : upperFate (ordinary (.S,.D) (0,0))=.changed := by decide +kernel

theorem ee_auto {L : Type} [Fintype L] [DecidableEq L] (e : L → Perm) :
    IsAutomorphism (fieldGraph .E .E L) (onLayers e) := by
  intro u v
  simp [fieldGraph,mem_twoLayerGraph,twoLayerEdge,FType.rel,typeE]

theorem auto_of_test {a b : FType} {L : Type} [Fintype L] [DecidableEq L] (e : L → Equiv.Perm (Sites a b))
    (h : ∀ u v,twoLayerEdge a.rel b.rel (onLayers e u) (onLayers e v)=twoLayerEdge a.rel b.rel u v) :
    IsAutomorphism (fieldGraph a b L) (onLayers e) := by
  intro u v
  simp only [fieldGraph,mem_twoLayerGraph,h u v]

theorem local_dr_auto {L : Type} [Fintype L] [DecidableEq L] :
    IsAutomorphism (fieldGraph .F .E L) (onLayers fun _ => drLocal) := by
  apply auto_of_test
  rintro ⟨i,j,l⟩ ⟨k,s,m⟩
  change twoLayerEdge typeF typeE ((drLocal (i,j)).1,(drLocal (i,j)).2,()) ((drLocal (k,s)).1,(drLocal (k,s)).2,())=
    twoLayerEdge typeF typeE (i,j,()) (k,s,())
  exact (by decide +kernel : ∀ i j k s,twoLayerEdge typeF typeE ((drLocal (i,j)).1,(drLocal (i,j)).2,())
    ((drLocal (k,s)).1,(drLocal (k,s)).2,())=twoLayerEdge typeF typeE (i,j,()) (k,s,())) i j k s

theorem ef_auto {L : Type} [Fintype L] [DecidableEq L] (q : Equiv.Perm (Fin 3)) :
    IsAutomorphism (fieldGraph .E .F L) (onLayers fun _ => q.prodCongr (Equiv.refl _)) := by
  apply auto_of_test
  rintro ⟨i,j,l⟩ ⟨k,s,m⟩
  simp [onLayers,twoLayerEdge,FType.rel,typeE]

theorem fe_auto {L : Type} [Fintype L] [DecidableEq L] (q : Equiv.Perm (Fin 3)) :
    IsAutomorphism (fieldGraph .F .E L) (onLayers fun _ => (Equiv.refl _).prodCongr q) := by
  apply auto_of_test
  rintro ⟨i,j,l⟩ ⟨k,s,m⟩
  simp [onLayers,twoLayerEdge,FType.rel,typeE]

end Sarkozy.RecordInduction.UpperRepair.Rename
