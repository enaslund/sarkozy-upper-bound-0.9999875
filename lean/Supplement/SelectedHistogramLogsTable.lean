module

public import Supplement.SelectedHistogramLogsData

/-! Kernel replay against the original bin endpoints, in chunks matching
`PaperNumbers.binEnds`. Each chunk checks both integer inequalities on every
record and requires exact agreement in length. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Selected.StagePrice.HistLogs

open Sarkozy.PaperNumbers

set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem rows0 : List.Forall₂ (fun n w => check n w = true) binEnds0 weights0 :=
  checkRows_sound (by decide +kernel)

private theorem rows1 : List.Forall₂ (fun n w => check n w = true) binEnds1 weights1 :=
  checkRows_sound (by decide +kernel)

private theorem rows2 : List.Forall₂ (fun n w => check n w = true) binEnds2 weights2 :=
  checkRows_sound (by decide +kernel)

private theorem rows3 : List.Forall₂ (fun n w => check n w = true) binEnds3 weights3 :=
  checkRows_sound (by decide +kernel)

private theorem rows4 : List.Forall₂ (fun n w => check n w = true) binEnds4 weights4 :=
  checkRows_sound (by decide +kernel)

private theorem rows5 : List.Forall₂ (fun n w => check n w = true) binEnds5 weights5 :=
  checkRows_sound (by decide +kernel)

private theorem rows6 : List.Forall₂ (fun n w => check n w = true) binEnds6 weights6 :=
  checkRows_sound (by decide +kernel)

private theorem rows7 : List.Forall₂ (fun n w => check n w = true) binEnds7 weights7 :=
  checkRows_sound (by decide +kernel)

private theorem rows8 : List.Forall₂ (fun n w => check n w = true) binEnds8 weights8 :=
  checkRows_sound (by decide +kernel)

private theorem rows9 : List.Forall₂ (fun n w => check n w = true) binEnds9 weights9 :=
  checkRows_sound (by decide +kernel)

private theorem rows10 : List.Forall₂ (fun n w => check n w = true) binEnds10 weights10 :=
  checkRows_sound (by decide +kernel)

private theorem rows11 : List.Forall₂ (fun n w => check n w = true) binEnds11 weights11 :=
  checkRows_sound (by decide +kernel)

private theorem rows12 : List.Forall₂ (fun n w => check n w = true) binEnds12 weights12 :=
  checkRows_sound (by decide +kernel)

private theorem rows13 : List.Forall₂ (fun n w => check n w = true) binEnds13 weights13 :=
  checkRows_sound (by decide +kernel)

private theorem rows14 : List.Forall₂ (fun n w => check n w = true) binEnds14 weights14 :=
  checkRows_sound (by decide +kernel)

private theorem rows15 : List.Forall₂ (fun n w => check n w = true) binEnds15 weights15 :=
  checkRows_sound (by decide +kernel)

private theorem rows16 : List.Forall₂ (fun n w => check n w = true) binEnds16 weights16 :=
  checkRows_sound (by decide +kernel)

private theorem rows17 : List.Forall₂ (fun n w => check n w = true) binEnds17 weights17 :=
  checkRows_sound (by decide +kernel)

private theorem rows18 : List.Forall₂ (fun n w => check n w = true) binEnds18 weights18 :=
  checkRows_sound (by decide +kernel)

private theorem rows19 : List.Forall₂ (fun n w => check n w = true) binEnds19 weights19 :=
  checkRows_sound (by decide +kernel)

private theorem rows20 : List.Forall₂ (fun n w => check n w = true) binEnds20 weights20 :=
  checkRows_sound (by decide +kernel)

private theorem rows21 : List.Forall₂ (fun n w => check n w = true) binEnds21 weights21 :=
  checkRows_sound (by decide +kernel)

private theorem rows22 : List.Forall₂ (fun n w => check n w = true) binEnds22 weights22 :=
  checkRows_sound (by decide +kernel)

private theorem rows23 : List.Forall₂ (fun n w => check n w = true) binEnds23 weights23 :=
  checkRows_sound (by decide +kernel)

private theorem rows24 : List.Forall₂ (fun n w => check n w = true) binEnds24 weights24 :=
  checkRows_sound (by decide +kernel)

private theorem rows25 : List.Forall₂ (fun n w => check n w = true) binEnds25 weights25 :=
  checkRows_sound (by decide +kernel)

private theorem rows26 : List.Forall₂ (fun n w => check n w = true) binEnds26 weights26 :=
  checkRows_sound (by decide +kernel)

private theorem rows27 : List.Forall₂ (fun n w => check n w = true) binEnds27 weights27 :=
  checkRows_sound (by decide +kernel)

private theorem rows28 : List.Forall₂ (fun n w => check n w = true) binEnds28 weights28 :=
  checkRows_sound (by decide +kernel)

theorem table_checked : List.Forall₂ (fun n w => check n w = true) binEnds logWeights :=
  List.rel_append rows0 <|
  List.rel_append rows1 <|
  List.rel_append rows2 <|
  List.rel_append rows3 <|
  List.rel_append rows4 <|
  List.rel_append rows5 <|
  List.rel_append rows6 <|
  List.rel_append rows7 <|
  List.rel_append rows8 <|
  List.rel_append rows9 <|
  List.rel_append rows10 <|
  List.rel_append rows11 <|
  List.rel_append rows12 <|
  List.rel_append rows13 <|
  List.rel_append rows14 <|
  List.rel_append rows15 <|
  List.rel_append rows16 <|
  List.rel_append rows17 <|
  List.rel_append rows18 <|
  List.rel_append rows19 <|
  List.rel_append rows20 <|
  List.rel_append rows21 <|
  List.rel_append rows22 <|
  List.rel_append rows23 <|
  List.rel_append rows24 <|
  List.rel_append rows25 <|
  List.rel_append rows26 <|
  List.rel_append rows27 <|
  rows28

end Sarkozy.RecordInduction.Selected.StagePrice.HistLogs
