import Bridge
/- Compare the imported proposition types, independently of their original
   proof terms. Where the types agree by reduction, Iff.rfl is sufficient.
   For comparison predicates use the general positive-denominator bridge.
   The four mixed signed/unsigned subtractions require a local inequality.
   The historical and replayed primality filters use different ranges. -/
namespace Statement
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem G01_01 : Bridge.Assertion Tafel.G01_01 ↔ Bridge.Assertion Replay.G01_01 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem G01_02 : Bridge.Assertion Tafel.G01_02 ↔ Bridge.Assertion Replay.G01_02 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem G01_03 : Bridge.Assertion Tafel.G01_03 ↔ Bridge.Assertion Replay.G01_03 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem G01_04 : Bridge.Assertion Tafel.G01_04 ↔ Bridge.Assertion Replay.G01_04 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem G01_05 : Bridge.Assertion Tafel.G01_05 ↔ Bridge.Assertion Replay.G01_05 := by
  unfold Bridge.Assertion
  exact and_congr (Bridge.disk 26 9 (by decide)) (and_congr (iff_of_eq (congrArg (· = 10) (Bridge.edge 0))) (iff_of_eq (congrArg (· = 8) (Bridge.edge 1))))

theorem G01_06 : Bridge.Assertion Tafel.G01_06 ↔ Bridge.Assertion Replay.G01_06 := by
  unfold Bridge.Assertion
  exact and_congr (Bridge.positive (Werk.detK 0) 1 72 4 (by decide) (by decide)) (Bridge.positive (Werk.detK 1) 2 72 9 (by decide) (by decide))

theorem G01_07 : Bridge.Assertion Tafel.G01_07 ↔ Bridge.Assertion Replay.G01_07 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem G02_01 : Bridge.Assertion Tafel.G02_01 ↔ Bridge.Assertion Replay.G02_01 := by
  exact Iff.rfl

theorem G02_02 : Bridge.Assertion Tafel.G02_02 ↔ Bridge.Assertion Replay.G02_02 := by
  exact Iff.rfl

theorem G02_03 : Bridge.Assertion Tafel.G02_03 ↔ Bridge.Assertion Replay.G02_03 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem G02_04 : Bridge.Assertion Tafel.G02_04 ↔ Bridge.Assertion Replay.G02_04 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem G02_05 : Bridge.Assertion Tafel.G02_05 ↔ Bridge.Assertion Replay.G02_05 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem G02_06 : Bridge.Assertion Tafel.G02_06 ↔ Bridge.Assertion Replay.G02_06 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem G02_07 : Bridge.Assertion Tafel.G02_07 ↔ Bridge.Assertion Replay.G02_07 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem G02_08 : Bridge.Assertion Tafel.G02_08 ↔ Bridge.Assertion Replay.G02_08 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem G02_09 : Bridge.Assertion Tafel.G02_09 ↔ Bridge.Assertion Replay.G02_09 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem E01 : Bridge.Assertion Tafel.E01 ↔ Bridge.Assertion Replay.E01 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem E02 : Bridge.Assertion Tafel.E02 ↔ Bridge.Assertion Replay.E02 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem E03 : Bridge.Assertion Tafel.E03 ↔ Bridge.Assertion Replay.E03 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem E04 : Bridge.Assertion Tafel.E04 ↔ Bridge.Assertion Replay.E04 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem E05 : Bridge.Assertion Tafel.E05 ↔ Bridge.Assertion Replay.E05 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem E06 : Bridge.Assertion Tafel.E06 ↔ Bridge.Assertion Replay.E06 := by
  exact Iff.rfl

theorem E07 : Bridge.Assertion Tafel.E07 ↔ Bridge.Assertion Replay.E07 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem E08 : Bridge.Assertion Tafel.E08 ↔ Bridge.Assertion Replay.E08 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem E09 : Bridge.Assertion Tafel.E09 ↔ Bridge.Assertion Replay.E09 := by
  exact Iff.rfl

theorem E10 : Bridge.Assertion Tafel.E10 ↔ Bridge.Assertion Replay.E10 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem E11 : Bridge.Assertion Tafel.E11 ↔ Bridge.Assertion Replay.E11 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem E12 : Bridge.Assertion Tafel.E12 ↔ Bridge.Assertion Replay.E12 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem E13 : Bridge.Assertion Tafel.E13 ↔ Bridge.Assertion Replay.E13 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem E14 : Bridge.Assertion Tafel.E14 ↔ Bridge.Assertion Replay.E14 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem E15 : Bridge.Assertion Tafel.E15 ↔ Bridge.Assertion Replay.E15 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem E16 : Bridge.Assertion Tafel.E16 ↔ Bridge.Assertion Replay.E16 := by
  exact Iff.rfl

theorem E17 : Bridge.Assertion Tafel.E17 ↔ Bridge.Assertion Replay.E17 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem E18 : Bridge.Assertion Tafel.E18 ↔ Bridge.Assertion Replay.E18 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem E19 : Bridge.Assertion Tafel.E19 ↔ Bridge.Assertion Replay.E19 := by
  exact Iff.rfl

theorem E20 : Bridge.Assertion Tafel.E20 ↔ Bridge.Assertion Replay.E20 := by
  exact Iff.rfl

theorem E21 : Bridge.Assertion Tafel.E21 ↔ Bridge.Assertion Replay.E21 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem E22 : Bridge.Assertion Tafel.E22 ↔ Bridge.Assertion Replay.E22 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem E23 : Bridge.Assertion Tafel.E23 ↔ Bridge.Assertion Replay.E23 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem E24 : Bridge.Assertion Tafel.E24 ↔ Bridge.Assertion Replay.E24 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem T01 : Bridge.Assertion Tafel.T01 ↔ Bridge.Assertion Replay.T01 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem T02 : Bridge.Assertion Tafel.T02 ↔ Bridge.Assertion Replay.T02 := by
  exact Iff.rfl

theorem T03 : Bridge.Assertion Tafel.T03 ↔ Bridge.Assertion Replay.T03 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem T04 : Bridge.Assertion Tafel.T04 ↔ Bridge.Assertion Replay.T04 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem T05 : Bridge.Assertion Tafel.T05 ↔ Bridge.Assertion Replay.T05 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem T06 : Bridge.Assertion Tafel.T06 ↔ Bridge.Assertion Replay.T06 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem T07 : Bridge.Assertion Tafel.T07 ↔ Bridge.Assertion Replay.T07 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem T08 : Bridge.Assertion Tafel.T08 ↔ Bridge.Assertion Replay.T08 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem T09 : Bridge.Assertion Tafel.T09 ↔ Bridge.Assertion Replay.T09 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem T10 : Bridge.Assertion Tafel.T10 ↔ Bridge.Assertion Replay.T10 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem T11 : Bridge.Assertion Tafel.T11 ↔ Bridge.Assertion Replay.T11 := by
  exact Iff.rfl

theorem T12 : Bridge.Assertion Tafel.T12 ↔ Bridge.Assertion Replay.T12 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem K01 : Bridge.Assertion Tafel.K01 ↔ Bridge.Assertion Replay.K01 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem K02 : Bridge.Assertion Tafel.K02 ↔ Bridge.Assertion Replay.K02 := by
  exact Iff.rfl

theorem K03 : Bridge.Assertion Tafel.K03 ↔ Bridge.Assertion Replay.K03 := by
  unfold Bridge.Assertion
  exact and_congr Iff.rfl (Bridge.nonnegative 2 1 1 (by decide))

theorem K04 : Bridge.Assertion Tafel.K04 ↔ Bridge.Assertion Replay.K04 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem K05 : Bridge.Assertion Tafel.K05 ↔ Bridge.Assertion Replay.K05 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem K06 : Bridge.Assertion Tafel.K06 ↔ Bridge.Assertion Replay.K06 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem K07 : Bridge.Assertion Tafel.K07 ↔ Bridge.Assertion Replay.K07 := by
  exact Iff.rfl

theorem K08 : Bridge.Assertion Tafel.K08 ↔ Bridge.Assertion Replay.K08 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem K09 : Bridge.Assertion Tafel.K09 ↔ Bridge.Assertion Replay.K09 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem K10 : Bridge.Assertion Tafel.K10 ↔ Bridge.Assertion Replay.K10 := by
  exact Iff.rfl

theorem K11 : Bridge.Assertion Tafel.K11 ↔ Bridge.Assertion Replay.K11 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem K12 : Bridge.Assertion Tafel.K12 ↔ Bridge.Assertion Replay.K12 := by
  exact Iff.rfl

theorem B01 : Bridge.Assertion Tafel.B01 ↔ Bridge.Assertion Replay.B01 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem B02 : Bridge.Assertion Tafel.B02 ↔ Bridge.Assertion Replay.B02 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem B03 : Bridge.Assertion Tafel.B03 ↔ Bridge.Assertion Replay.B03 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem B04 : Bridge.Assertion Tafel.B04 ↔ Bridge.Assertion Replay.B04 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem V01 : Bridge.Assertion Tafel.V01 ↔ Bridge.Assertion Replay.V01 := by
  exact Iff.rfl

theorem V02 : Bridge.Assertion Tafel.V02 ↔ Bridge.Assertion Replay.V02 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem V03 : Bridge.Assertion Tafel.V03 ↔ Bridge.Assertion Replay.V03 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem V04 : Bridge.Assertion Tafel.V04 ↔ Bridge.Assertion Replay.V04 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem V05 : Bridge.Assertion Tafel.V05 ↔ Bridge.Assertion Replay.V05 := by
  exact Iff.rfl

theorem V06 : Bridge.Assertion Tafel.V06 ↔ Bridge.Assertion Replay.V06 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem V07 : Bridge.Assertion Tafel.V07 ↔ Bridge.Assertion Replay.V07 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem V08 : Bridge.Assertion Tafel.V08 ↔ Bridge.Assertion Replay.V08 := by
  exact Iff.rfl

theorem V09 : Bridge.Assertion Tafel.V09 ↔ Bridge.Assertion Replay.V09 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem V10 : Bridge.Assertion Tafel.V10 ↔ Bridge.Assertion Replay.V10 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem V11 : Bridge.Assertion Tafel.V11 ↔ Bridge.Assertion Replay.V11 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem V12 : Bridge.Assertion Tafel.V12 ↔ Bridge.Assertion Replay.V12 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem V13 : Bridge.Assertion Tafel.V13 ↔ Bridge.Assertion Replay.V13 := by
  exact Iff.rfl

theorem V14 : Bridge.Assertion Tafel.V14 ↔ Bridge.Assertion Replay.V14 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem V15 : Bridge.Assertion Tafel.V15 ↔ Bridge.Assertion Replay.V15 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem V16 : Bridge.Assertion Tafel.V16 ↔ Bridge.Assertion Replay.V16 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem D01 : Bridge.Assertion Tafel.D01 ↔ Bridge.Assertion Replay.D01 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem D02 : Bridge.Assertion Tafel.D02 ↔ Bridge.Assertion Replay.D02 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem D03 : Bridge.Assertion Tafel.D03 ↔ Bridge.Assertion Replay.D03 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem D04 : Bridge.Assertion Tafel.D04 ↔ Bridge.Assertion Replay.D04 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem D05 : Bridge.Assertion Tafel.D05 ↔ Bridge.Assertion Replay.D05 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem D06 : Bridge.Assertion Tafel.D06 ↔ Bridge.Assertion Replay.D06 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem D07 : Bridge.Assertion Tafel.D07 ↔ Bridge.Assertion Replay.D07 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem D08 : Bridge.Assertion Tafel.D08 ↔ Bridge.Assertion Replay.D08 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem D09 : Bridge.Assertion Tafel.D09 ↔ Bridge.Assertion Replay.D09 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem D10 : Bridge.Assertion Tafel.D10 ↔ Bridge.Assertion Replay.D10 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem D11 : Bridge.Assertion Tafel.D11 ↔ Bridge.Assertion Replay.D11 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem D12 : Bridge.Assertion Tafel.D12 ↔ Bridge.Assertion Replay.D12 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem D13 : Bridge.Assertion Tafel.D13 ↔ Bridge.Assertion Replay.D13 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem D14 : Bridge.Assertion Tafel.D14 ↔ Bridge.Assertion Replay.D14 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem D15 : Bridge.Assertion Tafel.D15 ↔ Bridge.Assertion Replay.D15 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem D16 : Bridge.Assertion Tafel.D16 ↔ Bridge.Assertion Replay.D16 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem D17 : Bridge.Assertion Tafel.D17 ↔ Bridge.Assertion Replay.D17 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem D18 : Bridge.Assertion Tafel.D18 ↔ Bridge.Assertion Replay.D18 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem D19 : Bridge.Assertion Tafel.D19 ↔ Bridge.Assertion Replay.D19 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem D20 : Bridge.Assertion Tafel.D20 ↔ Bridge.Assertion Replay.D20 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem I01 : Bridge.Assertion Tafel.I01 ↔ Bridge.Assertion Replay.I01 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem I02 : Bridge.Assertion Tafel.I02 ↔ Bridge.Assertion Replay.I02 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem I03 : Bridge.Assertion Tafel.I03 ↔ Bridge.Assertion Replay.I03 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem I04 : Bridge.Assertion Tafel.I04 ↔ Bridge.Assertion Replay.I04 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem I05 : Bridge.Assertion Tafel.I05 ↔ Bridge.Assertion Replay.I05 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem I06 : Bridge.Assertion Tafel.I06 ↔ Bridge.Assertion Replay.I06 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem I07 : Bridge.Assertion Tafel.I07 ↔ Bridge.Assertion Replay.I07 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem I08 : Bridge.Assertion Tafel.I08 ↔ Bridge.Assertion Replay.I08 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem I09 : Bridge.Assertion Tafel.I09 ↔ Bridge.Assertion Replay.I09 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem I10 : Bridge.Assertion Tafel.I10 ↔ Bridge.Assertion Replay.I10 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem I11 : Bridge.Assertion Tafel.I11 ↔ Bridge.Assertion Replay.I11 := by
  exact Iff.rfl

theorem I12 : Bridge.Assertion Tafel.I12 ↔ Bridge.Assertion Replay.I12 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem I13 : Bridge.Assertion Tafel.I13 ↔ Bridge.Assertion Replay.I13 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem I14 : Bridge.Assertion Tafel.I14 ↔ Bridge.Assertion Replay.I14 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem I15 : Bridge.Assertion Tafel.I15 ↔ Bridge.Assertion Replay.I15 := by
  exact Iff.rfl

theorem M01 : Bridge.Assertion Tafel.M01 ↔ Bridge.Assertion Replay.M01 := by
  exact Iff.rfl

theorem M02 : Bridge.Assertion Tafel.M02 ↔ Bridge.Assertion Replay.M02 := by
  unfold Bridge.Assertion
  exact Bridge.nonnegative 8 3 5 (by decide)

theorem M03 : Bridge.Assertion Tafel.M03 ↔ Bridge.Assertion Replay.M03 := by
  exact Iff.rfl

theorem M04 : Bridge.Assertion Tafel.M04 ↔ Bridge.Assertion Replay.M04 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem M05 : Bridge.Assertion Tafel.M05 ↔ Bridge.Assertion Replay.M05 := by
  exact Iff.rfl

theorem M06 : Bridge.Assertion Tafel.M06 ↔ Bridge.Assertion Replay.M06 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem M07 : Bridge.Assertion Tafel.M07 ↔ Bridge.Assertion Replay.M07 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem M08 : Bridge.Assertion Tafel.M08 ↔ Bridge.Assertion Replay.M08 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem M09 : Bridge.Assertion Tafel.M09 ↔ Bridge.Assertion Replay.M09 := by
  exact Iff.rfl

theorem M10 : Bridge.Assertion Tafel.M10 ↔ Bridge.Assertion Replay.M10 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem M11 : Bridge.Assertion Tafel.M11 ↔ Bridge.Assertion Replay.M11 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem M12 : Bridge.Assertion Tafel.M12 ↔ Bridge.Assertion Replay.M12 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem F01 : Bridge.Assertion Tafel.F01 ↔ Bridge.Assertion Replay.F01 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem F02 : Bridge.Assertion Tafel.F02 ↔ Bridge.Assertion Replay.F02 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem F03 : Bridge.Assertion Tafel.F03 ↔ Bridge.Assertion Replay.F03 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem F04 : Bridge.Assertion Tafel.F04 ↔ Bridge.Assertion Replay.F04 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem F05 : Bridge.Assertion Tafel.F05 ↔ Bridge.Assertion Replay.F05 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem F06 : Bridge.Assertion Tafel.F06 ↔ Bridge.Assertion Replay.F06 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem F07 : Bridge.Assertion Tafel.F07 ↔ Bridge.Assertion Replay.F07 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem F08 : Bridge.Assertion Tafel.F08 ↔ Bridge.Assertion Replay.F08 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem F09 : Bridge.Assertion Tafel.F09 ↔ Bridge.Assertion Replay.F09 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem F10 : Bridge.Assertion Tafel.F10 ↔ Bridge.Assertion Replay.F10 := by
  exact Iff.rfl

theorem S01 : Bridge.Assertion Tafel.S01 ↔ Bridge.Assertion Replay.S01 := by
  exact Iff.rfl

theorem S02 : Bridge.Assertion Tafel.S02 ↔ Bridge.Assertion Replay.S02 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem S03 : Bridge.Assertion Tafel.S03 ↔ Bridge.Assertion Replay.S03 := by
  exact Iff.rfl

theorem S04 : Bridge.Assertion Tafel.S04 ↔ Bridge.Assertion Replay.S04 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem S05 : Bridge.Assertion Tafel.S05 ↔ Bridge.Assertion Replay.S05 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem S06 : Bridge.Assertion Tafel.S06 ↔ Bridge.Assertion Replay.S06 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem S07 : Bridge.Assertion Tafel.S07 ↔ Bridge.Assertion Replay.S07 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem S08 : Bridge.Assertion Tafel.S08 ↔ Bridge.Assertion Replay.S08 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem S09 : Bridge.Assertion Tafel.S09 ↔ Bridge.Assertion Replay.S09 := by
  unfold Bridge.Assertion
  exact Bridge.nonnegative 4 4 0 (by decide)

theorem S10 : Bridge.Assertion Tafel.S10 ↔ Bridge.Assertion Replay.S10 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem S11 : Bridge.Assertion Tafel.S11 ↔ Bridge.Assertion Replay.S11 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem S12 : Bridge.Assertion Tafel.S12 ↔ Bridge.Assertion Replay.S12 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem S13 : Bridge.Assertion Tafel.S13 ↔ Bridge.Assertion Replay.S13 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem S14 : Bridge.Assertion Tafel.S14 ↔ Bridge.Assertion Replay.S14 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem S15 : Bridge.Assertion Tafel.S15 ↔ Bridge.Assertion Replay.S15 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem S16 : Bridge.Assertion Tafel.S16 ↔ Bridge.Assertion Replay.S16 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem S17 : Bridge.Assertion Tafel.S17 ↔ Bridge.Assertion Replay.S17 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem S18 : Bridge.Assertion Tafel.S18 ↔ Bridge.Assertion Replay.S18 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem P01 : Bridge.Assertion Tafel.P01 ↔ Bridge.Assertion Replay.P01 := by
  exact Iff.rfl

theorem P02 : Bridge.Assertion Tafel.P02 ↔ Bridge.Assertion Replay.P02 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem P03 : Bridge.Assertion Tafel.P03 ↔ Bridge.Assertion Replay.P03 := by
  exact Iff.rfl

theorem P04 : Bridge.Assertion Tafel.P04 ↔ Bridge.Assertion Replay.P04 := by
  unfold Bridge.Assertion
  rw [show Tafel.primeTrial = Replay.primeTrial from funext Bridge.trial]

theorem P05 : Bridge.Assertion Tafel.P05 ↔ Bridge.Assertion Replay.P05 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem R01_01 : Bridge.Assertion Tafel.R01_01 ↔ Bridge.Assertion Replay.R01_01 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem R01_02 : Bridge.Assertion Tafel.R01_02 ↔ Bridge.Assertion Replay.R01_02 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem R01_03 : Bridge.Assertion Tafel.R01_03 ↔ Bridge.Assertion Replay.R01_03 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem R02_01 : Bridge.Assertion Tafel.R02_01 ↔ Bridge.Assertion Replay.R02_01 := by
  exact Iff.rfl

theorem R02_02 : Bridge.Assertion Tafel.R02_02 ↔ Bridge.Assertion Replay.R02_02 := by
  exact Iff.rfl

theorem R02_03 : Bridge.Assertion Tafel.R02_03 ↔ Bridge.Assertion Replay.R02_03 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem R03_01 : Bridge.Assertion Tafel.R03_01 ↔ Bridge.Assertion Replay.R03_01 := by
  exact Iff.rfl

theorem R03_02 : Bridge.Assertion Tafel.R03_02 ↔ Bridge.Assertion Replay.R03_02 := by
  exact Iff.rfl

theorem R03_03 : Bridge.Assertion Tafel.R03_03 ↔ Bridge.Assertion Replay.R03_03 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem R04_01 : Bridge.Assertion Tafel.R04_01 ↔ Bridge.Assertion Replay.R04_01 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem R04_02 : Bridge.Assertion Tafel.R04_02 ↔ Bridge.Assertion Replay.R04_02 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem R04_03 : Bridge.Assertion Tafel.R04_03 ↔ Bridge.Assertion Replay.R04_03 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem R05_01 : Bridge.Assertion Tafel.R05_01 ↔ Bridge.Assertion Replay.R05_01 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem R05_02 : Bridge.Assertion Tafel.R05_02 ↔ Bridge.Assertion Replay.R05_02 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem R05_03 : Bridge.Assertion Tafel.R05_03 ↔ Bridge.Assertion Replay.R05_03 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem R06_01 : Bridge.Assertion Tafel.R06_01 ↔ Bridge.Assertion Replay.R06_01 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem R06_02 : Bridge.Assertion Tafel.R06_02 ↔ Bridge.Assertion Replay.R06_02 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem R06_03 : Bridge.Assertion Tafel.R06_03 ↔ Bridge.Assertion Replay.R06_03 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem R07_01 : Bridge.Assertion Tafel.R07_01 ↔ Bridge.Assertion Replay.R07_01 := by
  exact Iff.rfl

theorem R07_02 : Bridge.Assertion Tafel.R07_02 ↔ Bridge.Assertion Replay.R07_02 := by
  exact Iff.rfl

theorem R07_03 : Bridge.Assertion Tafel.R07_03 ↔ Bridge.Assertion Replay.R07_03 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem R08_01 : Bridge.Assertion Tafel.R08_01 ↔ Bridge.Assertion Replay.R08_01 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem R08_02 : Bridge.Assertion Tafel.R08_02 ↔ Bridge.Assertion Replay.R08_02 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem R08_03 : Bridge.Assertion Tafel.R08_03 ↔ Bridge.Assertion Replay.R08_03 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem R09_01 : Bridge.Assertion Tafel.R09_01 ↔ Bridge.Assertion Replay.R09_01 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem R09_02 : Bridge.Assertion Tafel.R09_02 ↔ Bridge.Assertion Replay.R09_02 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem R09_03 : Bridge.Assertion Tafel.R09_03 ↔ Bridge.Assertion Replay.R09_03 := by
  unfold Bridge.Assertion
  repeat' first | exact Iff.rfl | apply and_congr | apply Bridge.positive

theorem R10_01 : Bridge.Assertion Tafel.R10_01 ↔ Bridge.Assertion Replay.R10_01 := by
  unfold Bridge.Assertion
  exact and_congr Iff.rfl (Bridge.nonnegative 90 84 6 (by decide))

theorem R10_02 : Bridge.Assertion Tafel.R10_02 ↔ Bridge.Assertion Replay.R10_02 := by
  exact Iff.rfl

theorem R10_03 : Bridge.Assertion Tafel.R10_03 ↔ Bridge.Assertion Replay.R10_03 := by
  exact Iff.rfl

theorem R11_01 : Bridge.Assertion Tafel.R11_01 ↔ Bridge.Assertion Replay.R11_01 := by
  exact Iff.rfl

theorem R11_02 : Bridge.Assertion Tafel.R11_02 ↔ Bridge.Assertion Replay.R11_02 := by
  exact Iff.rfl

theorem R11_03 : Bridge.Assertion Tafel.R11_03 ↔ Bridge.Assertion Replay.R11_03 := by
  exact Iff.rfl

theorem R12_01 : Bridge.Assertion Tafel.R12_01 ↔ Bridge.Assertion Replay.R12_01 := by
  exact Iff.rfl

theorem R12_02 : Bridge.Assertion Tafel.R12_02 ↔ Bridge.Assertion Replay.R12_02 := by
  exact Iff.rfl

theorem R12_03 : Bridge.Assertion Tafel.R12_03 ↔ Bridge.Assertion Replay.R12_03 := by
  exact Iff.rfl

end Statement
