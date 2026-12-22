module

public import Supplement.PhysicalSelectedJointOrientationChoices
public import Supplement.PhysicalSelectedJointOrientationSites

/-! An actual matching parity class contains exactly two words. Replacing
the common matching orientation preserves every symmetric/skew entry, raw
coefficient, and local spectral cap. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production Sarkozy.Structured Sarkozy.Comparison
  Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.OpsVariance Sarkozy.Variance
  Sarkozy.FirstStagePaper Sarkozy.TheoremCBlock Sarkozy.PartVRecords ChosenMiddle

set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option linter.constructorNameAsVariable false
attribute [local irreducible] matchingWords matchingParityKey matchingParityGroup matchingKeys

/-- A fixed support and its sitewise skew assignment determine a single
native word in each orientation, with the same two priced coefficients. -/
structure MatchingClassPair {T : Type} [DecidableEq T] (W : Finset T) (side : T → Bool) (raw cap spectral : T → ℝ) where
  left : T
  right : T
  group : W={left,right}
  distinct : left≠right
  left_side : side left=true
  right_side : side right=false
  raw_eq : raw left=raw right
  cap_eq : cap left=cap right
  spectral_eq : spectral left=spectral right

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) {G : Refinement (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily}
  {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (I := (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily)
    (prefixOnly (I := U.toPrefix (hMR := hMR) (hFour := hFour) prices) G) d)

section Retag

variable {L : ℕ} (ω : Choice ((productionData H).CL.T L))
  (s : ∀ a∈Choice.support ω,MatchingSiteTags (nativeVariancePool (hMR:=hMR) (hFour:=hFour) U L a)
    ((productionData H).CL.πt L a) (fun j => middleProductMatching hW L j false a) (fun j => middleProductFold hW L j a))

private noncomputable def physicalTags (a : ScaleAtom L) (h : a∈Choice.support ω) : Fin 2 → (productionData H).CL.T L a :=
  (s a h).tag

private noncomputable def physicalRetag (j : Fin 2) : Choice ((productionData H).CL.T L) :=
  MatchingRetag.word ω (fun a h => (s a h).tag) j

local notation "v" => physicalRetag U H ω s
local notation "X" => Choice.support ω
local notation "tags" => physicalTags U H ω s

private theorem retag_support (j : Fin 2) : Choice.support (v j)=X :=
  MatchingRetag.word_support ω tags j

private theorem retag_key (j : Fin 2) : matchingParityKey U H L (v j)=matchingParityKey U H L ω := by
  classical
  unfold matchingParityKey
  have hp : (fun a => ((v j) a).map Prod.snd)=(fun a => (ω a).map Prod.snd) := MatchingRetag.word_parity ω tags j
  rw [retag_support U H ω s j,hp]

private theorem retag_native (j : Fin 2) : NativeVarianceWord (hMR:=hMR) (hFour:=hFour) U L (v j) := by
  classical
  intro a t e ht
  by_cases ha : a∈X
  · obtain ⟨u,c,hu⟩ := MatchingRetag.some_of_mem ω ha
    have h : some (tags a ha j,c)=some (t,e) := (MatchingRetag.word_some ω tags j hu).symm.trans ht
    exact (Prod.mk.inj (Option.some.inj h)).1 ▸ (s a ha).mem j
  · have hz : v j a=none := MatchingRetag.word_none ω tags j ha
    have impossible : (none : Option ((productionData H).CL.T L a × ChangeType))=some (t,e) := hz.symm.trans ht
    cases impossible

private theorem retag_oriented (j : Fin 2) : NativeMatchingOrientation U H L (v j) j := by
  exact MatchingRetag.word_law ω tags j (fun _ => 0)
    (fun a => (nativeVariancePool (hMR:=hMR) (hFour:=hFour) U L a).weight)
    (fun _ x => signedIntegral x) (fun a k => middleProductMatching hW L k false a) (fun a ha => (s a ha).law)

private theorem retag_hgroup (hsel : IsSelection ω) (j : Fin 2) : v j∈matchingParityGroup U H L (matchingParityKey U H L ω) := by
  classical
  unfold matchingParityGroup matchingWords
  simp only [mem_filter,mem_univ,true_and]
  have hsel' : IsSelection (v j) := MatchingRetag.word_selection ω tags j hsel
  refine ⟨⟨hsel',retag_native U H ω s j,?_,⟨j,retag_oriented U H ω s j⟩⟩,retag_key U H ω s j⟩
  rintro ⟨f,hf⟩
  obtain ⟨a,ha⟩ := (support_nonempty_iff ω).mpr hsel.1
  have hv : a∈Choice.support (v j) := (retag_support U H ω s j).symm ▸ ha
  exact (s a ha).separate j f ((retag_oriented U H ω s j a hv).symm.trans (hf a hv))

private theorem retag_side0 : matchingWordLeft U H L (v 0)=true := by
  classical
  unfold matchingWordLeft
  exact ite_eq_left (retag_oriented U H ω s 0)

private theorem retag_side1 (hsel : IsSelection ω) : matchingWordLeft U H L (v 1)=false := by
  classical
  unfold matchingWordLeft
  apply ite_eq_right
  intro hj
  obtain ⟨a,ha⟩ := (support_nonempty_iff ω).mpr hsel.1
  have hv : a∈Choice.support (v 1) := (retag_support U H ω s 1).symm ▸ ha
  exact (by decide : (1:Fin 2)≠0) ((s a ha).injective ((retag_oriented U H ω s 1 a hv).symm.trans (hj a hv)))

private theorem retag_group (hsel : IsSelection ω) : matchingParityGroup U H L (matchingParityKey U H L ω)={v 0,v 1} := by
  classical
  ext z
  constructor
  · intro hz
    unfold matchingParityGroup at hz
    obtain ⟨hz,hk⟩ := mem_filter.mp hz
    obtain ⟨_,hzN,_,⟨j,hj⟩⟩ := mem_matchingWords U H hz
    unfold matchingParityKey at hk
    have suppZ : Choice.support z=X := congrArg Prod.fst hk
    have parityZ : MatchingRetag.parity z=MatchingRetag.parity ω := congrArg Prod.snd hk
    have eq : z=v j := by
      funext a
      by_cases ha : a∈X
      · have hz' : a∈Choice.support z := suppZ.symm ▸ ha
        obtain ⟨t,e,ht⟩ := MatchingRetag.some_of_mem z hz'
        obtain ⟨u,c,hu⟩ := MatchingRetag.some_of_mem ω ha
        have hp : e=c := by
          simpa only [MatchingRetag.parity,ht,hu,Option.map_some,Option.some.injEq] using congrFun parityZ a
        have htag : t=tags a ha j := (s a ha).unique t (hzN a t e ht) j (by
          simpa only [nativeOldWeight,ht,Option.elim_some] using hj a hz')
        exact ht.trans ((congrArg some (Prod.ext htag hp)).trans (MatchingRetag.word_some ω tags j hu).symm)
      · exact (MatchingRetag.none_of_notMem z (fun h => ha (suppZ ▸ h))).trans (MatchingRetag.word_none ω tags j ha).symm
    rw [eq]
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> simp
  · intro he
    rcases mem_insert.mp he with rfl|he
    · exact retag_hgroup U H ω s hsel 0
    · exact (mem_singleton.mp he).symm ▸ retag_hgroup U H ω s hsel 1

private theorem retag_localCap : nativeWordCap U H L (v 0)=nativeWordCap U H L (v 1) := by
  classical
  funext a
  by_cases ha : a∈X
  · obtain ⟨t,e,ht⟩ := MatchingRetag.some_of_mem ω ha
    have hv (j : Fin 2) : v j a=some (tags a ha j,e) := MatchingRetag.word_some ω tags j ht
    unfold nativeWordCap
    rw [hv,hv]
    exact (s a ha).cap 0 1
  · have hv (j) : v j a=none := MatchingRetag.word_none ω tags j ha
    simp only [nativeWordCap,hv,Option.elim_none]

private noncomputable def supportCap {J : Type} (Y : Finset J) (c : J → ℝ) :=
  open Classical in if hy : Y.Nonempty then max 0 (Y.sup' hy c) else 0

private theorem retag_spectral : wordSpectralCap U H L (v 0)=wordSpectralCap U H L (v 1) := by
  let hsup := (retag_support U H ω s 0).trans (retag_support U H ω s 1).symm
  exact congrArg₂ supportCap hsup (retag_localCap U H ω s)

private theorem retag_weight : monomial ((productionData H).CL.πt L) (v 0)=monomial ((productionData H).CL.πt L) (v 1) :=
  MatchingRetag.monomial_eq ω tags 0 _ (fun a ha => (s a ha).price) 1

include s in
private theorem retag_pair (hsel : IsSelection ω) :
    Nonempty (MatchingClassPair (matchingParityGroup U H L (matchingParityKey U H L ω)) (matchingWordLeft U H L)
      (monomial ((productionData H).CL.πt L)) (wordSpectralCap U H L) (wordCreditWeight U H L)) := by
  have h₀ := retag_side0 U H ω s
  have h₁ := retag_side1 U H ω s hsel
  have hd : v 0≠v 1 := fun h => Bool.noConfusion (h₀.symm.trans ((congrArg (matchingWordLeft U H L) h).trans h₁))
  have hraw := retag_weight U H ω s
  have hcap := retag_spectral U H ω s
  exact ⟨⟨v 0,v 1,retag_group U H ω s hsel,hd,h₀,h₁,hraw,hcap,congrArg₂ (fun a k : ℝ => a/(1-k)) hraw hcap⟩⟩

end Retag

private theorem matching_class_pair_word (L : ℕ) (ω : Choice ((productionData H).CL.T L)) (hω : ω∈matchingWords U H L) :
    Nonempty (MatchingClassPair (matchingParityGroup U H L (matchingParityKey U H L ω)) (matchingWordLeft U H L)
      (monomial ((productionData H).CL.πt L)) (wordSpectralCap U H L) (wordCreditWeight U H L)) := by
  classical
  obtain ⟨hsel,hw,_,_⟩ := mem_matchingWords U H hω
  let hm := native_middle_support U H L ω hw
  let s (a : ScaleAtom L) (ha : a∈Choice.support ω) := Classical.choice (matchingSiteTags_nonempty U H L hm ha)
  exact retag_pair U H ω s hsel

/-- Every realized matching class contains its two common orientations and
no additional native tags. Both weights are the original selected prices. -/
theorem physical_matching_class_pair (L : ℕ) (k : MatchingParityKey L) (hk : k∈matchingKeys U H L) :
    Nonempty (MatchingClassPair (matchingParityGroup U H L k) (matchingWordLeft U H L)
      (monomial ((productionData H).CL.πt L)) (wordSpectralCap U H L) (wordCreditWeight U H L)) := by
  unfold matchingKeys at hk
  obtain ⟨ω,hω,e⟩ := mem_image.mp hk
  rw [←e]
  exact matching_class_pair_word U H L ω hω

end Sarkozy.RecordInduction.Selected.Repair
