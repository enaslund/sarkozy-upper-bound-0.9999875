module

public import Supplement.PhysicalUpperLineDenseSynthesis
public import Supplement.SelectedUpperObservedBlocks

/-! The visible coefficient matrix is the actual principal block on the
twelve observed labels of the common eighteen-site physical dictionary. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge
open Finset Sarkozy.SpectralC Sarkozy.SpectralD.StarMatrix Nine.Soft
abbrev V12 := Fin 12
def emb : V12 ↪ I := Fin.castLEEmb (by decide)
noncomputable def down (S : Finset I) := S.preimage emb emb.injective.injOn

theorem map_down (S : Finset I) (hs : S⊆observedSites) : (down S).map emb=S := by
  ext i
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_map.mp h
    exact mem_preimage.mp hj
  · intro hi
    have b : i.val<12 := (mem_filter.mp (hs hi)).2
    let j : V12 := ⟨i.val,b⟩
    have e : emb j=i := Fin.ext rfl
    exact mem_map.mpr ⟨j,mem_preimage.mpr (e.symm ▸ hi),e⟩

private theorem down_card (S : Finset I) (h : S⊆observedSites) : (down S).card=S.card := by
  rw [←card_map (f:=emb),map_down S h]

noncomputable def chartSmall {v : Fin 3} (a : seen v) : Keys 12 :=
  match a with
  | ⟨.inl j,h⟩ => .inl ⟨j.val,(mem_filter.mp (show j∈observedSites from (mem_filter.mp h).2)).2⟩
  | ⟨.inr S,h⟩ => .inr ⟨down S.val,mem_filter.mpr ⟨mem_univ _,by
      rw [down_card S.val ((mem_filter.mp h).2)]
      exact (sizes v S).1⟩⟩

def inflate : Keys 12 → Keys 18
  | .inl i => .inl (emb i)
  | .inr S => .inr ⟨S.val.map emb,mem_filter.mpr ⟨mem_univ _,by rw [card_map];exact (mem_filter.mp S.property).2⟩⟩

theorem inflate_chart {v : Fin 3} (a : seen v) : inflate (chartSmall a)=includeKey v a.val := by
  rcases a with ⟨j|S,h⟩
  · rfl
  · apply congrArg Sum.inr
    apply Subtype.ext
    exact map_down S.val ((mem_filter.mp h).2)

noncomputable def smallEmbedding (v : Fin 3) : seen v ↪ Keys 12 where
  toFun := chartSmall
  inj' a b e := Subtype.ext ((includeKey v).injective ((inflate_chart a).symm.trans ((congrArg inflate e).trans (inflate_chart b))))

private theorem entry_sites (v : Fin 3) (a : Fin 5) (i j : V12) :
    PSD.entry ((data v false).matrix a) (emb i) (emb j)=PSD.entry ((data v true).matrix a) i j := by
  rw [←cached_eq,←cached_eq]
  simp only [cached,PSD.entry,Vector.getElem_ofFn]
  rfl

private theorem factor_sites (v : Fin 3) (a : Fin 5) :
    (data v false).factor a = (data v true).factor a := rfl

private theorem left_sites (v : Fin 3) (i : V12) (S : Finset V12) :
    leftQ (data v false) (emb i) (S.map emb) = leftQ (data v true) i S := by
  unfold leftQ
  refine sum_congr rfl fun a _ => ?_
  rw [prod_map]
  exact congrArg₂ (· * ·) (factor_sites v a) (prod_congr rfl fun j _ => entry_sites v a i j)

private theorem right_sites (v : Fin 3) (S : Finset V12) (i : V12) :
    rightQ (data v false) (S.map emb) (emb i) = rightQ (data v true) S i := by
  unfold rightQ
  refine sum_congr rfl fun a _ => ?_
  rw [prod_map]
  exact congrArg₂ (· * ·) (factor_sites v a) (prod_congr rfl fun j _ => entry_sites v a j i)

private theorem entries0 (v : Fin 3) (a b : Keys 12) :
    m0 (data v false) (inflate a) (inflate b) = m0 (data v true) a b := by
  rcases a with i|S <;> rcases b with j|T
  · rfl
  · change (-1 : ℝ) ^ (T.val.map emb).card * (leftQ _ _ _ : ℝ) = _
    rw [card_map]
    exact congrArg (fun q : ℚ => (-1 : ℝ) ^ T.val.card * (q : ℝ)) (left_sites v i T.val)
  · exact congrArg (fun q : ℚ => (q : ℝ)) (right_sites v S.val j)
  · rfl

private theorem entries1 (v : Fin 3) (a b : Keys 12) :
    m1 (data v false) (inflate a) (inflate b) = m1 (data v true) a b := by
  rcases a with i|S <;> rcases b with j|T
  · apply congrArg (fun q : ℚ => (q : ℝ))
    exact sum_congr rfl fun a _ => congrArg₂ (· * ·) (factor_sites v a) (entry_sites v a i j)
  all_goals rfl

abbrev predicate (v : Fin 3) := @Visible (dictionary v) observedSites

theorem principal_norm (v : Fin 3) (sk : Bool) :
    let M := if sk then skewM (sparse0 v) else symM (sparse0 v)
    let N := if sk then symM (sparse1 v) else skewM (sparse1 v)
    NormLe (matI (UpperPrime.ObservedBlocks.principal (predicate v) M)
      (UpperPrime.ObservedBlocks.principal (predicate v) N)) (cap v true sk:ℝ) := by
  intro M N
  have img : univ.image (Subtype.val : seen v → Feat I (dictionary v))=univ.filter (predicate v) := by
    ext a
    constructor
    · intro h
      obtain ⟨j, _, rfl⟩ := mem_image.mp h
      exact j.property
    · intro h
      exact mem_image.mpr ⟨⟨a, h⟩, mem_univ _, rfl⟩
  have pos : ∀ (v : Fin 3) (sk : Bool),0≤cap v true sk := by decide +kernel
  have e0 (i j : seen v) : sparse0 v i.val j.val=m0 (data v true) (chartSmall i) (chartSmall j) := by
    rw [←entries0,inflate_chart,inflate_chart]
    rcases i with ⟨_|_,_⟩ <;> rcases j with ⟨_|_,_⟩ <;> rfl
  have e1 (i j : seen v) : sparse1 v i.val j.val=m1 (data v true) (chartSmall i) (chartSmall j) := by
    rw [←entries1,inflate_chart,inflate_chart]
    rcases i with ⟨_|_,_⟩ <;> rcases j with ⟨_|_,_⟩ <;> rfl
  dsimp only [M,N]
  cases sk <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  · apply UpperPrime.ObservedBlocks.principal_norm_of_chart _ _ Subtype.val_injective img _ _ _ (by exact_mod_cast pos v false) _
      (Nine.Soft.Stars.compressed_norm (smallEmbedding v) (symmetric_norm v true))
    intro i j
    simp only [matI,symM,skewM,e0,e1]
    rfl
  · apply UpperPrime.ObservedBlocks.principal_norm_of_chart _ _ Subtype.val_injective img _ _ _ (by exact_mod_cast pos v true) _
      (Nine.Soft.Stars.compressed_norm (smallEmbedding v) (skew_norm v true))
    intro i j
    simp only [matI,symM,skewM,e0,e1]
    rfl

end Sarkozy.RecordInduction.UpperRepair.DenseMerge
