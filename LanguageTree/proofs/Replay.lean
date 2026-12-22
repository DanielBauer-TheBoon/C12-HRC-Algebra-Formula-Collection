import Std
/- New finite computations based on the printed statements of 12 December.
   E is exact cross multiplication on signed integers with positive denominators.
   The original proof arguments and type inferences are not stored in the printout. -/
namespace Replay
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def E (a b c d : Int) : Bool := decide (0 < b ∧ 0 < d ∧ a*d = c*b)
def ring : List (Int × Int) :=
  [(6,0),(5,3),(3,5),(0,6),(-3,5),(-5,3),(-6,0),(-5,-3),(-3,-5),(0,-6),(3,-5),(5,-3)]
def vertex (i : Nat) := ring.getD (i % 12) (0,0)
def detK (i : Nat) : Int :=
  let p := vertex i
  let q := vertex (i+1)
  p.1*q.2 - p.2*q.1
def edge2 (i : Nat) : Int :=
  let p := vertex i
  let q := vertex (i+1)
  (p.1-q.1)^2+(p.2-q.2)^2
def primeTrial (p : Nat) : Bool :=
  decide (2 ≤ p) && (List.range p).all (fun n => decide (n < 2) || p % n != 0)

theorem G01_01 : E (3 * 4) 4 3 1 ∧ E (2 * (3 + 4)) 2 7 1 ∧ 4 * 4 / 4 = 4 := by decide
theorem G01_02 : E (1 * 1) 2 1 2 ∧ 1 ^ 2 + 1 ^ 2 = 2 := by decide
theorem G01_03 : E (4 * 3) 2 6 1 ∧ E (3 * 2 ^ 4) 16 3 1 := by decide
theorem G01_04 : 4 * 3 = 12 ∧ E ((4 + 2) * 3) 2 9 1 := by decide
theorem G01_05 : E (((List.range 12).map detK).foldl (· + ·) 0) 72 26 9 ∧ edge2 0 = 10 ∧ edge2 1 = 8 := by decide
theorem G01_06 : E (detK 0) 72 1 4 ∧ E (detK 1) 72 2 9 := by decide
theorem G01_07 : E (26 * 2) 9 52 9 ∧ 2 ^ 2 + 3 ^ 2 = 13 ∧ 2 ^ 2 * 3 ^ 2 + 1 = 37 ∧ 2 ^ 2 * 2 ^ 2 + 2 ^ 2 = 20 := by decide
theorem G02_01 : 2 ^ 3 = 8 ∧ 6 * 2 ^ 2 = 24 ∧ 3 * 2 ^ 2 = 12 := by decide
theorem G02_02 : 2 * 3 * 4 = 24 ∧ 2 * (2 * 3 + 3 * 4 + 4 * 2) = 52 ∧ 2 ^ 2 + 3 ^ 2 + 4 ^ 2 = 29 := by decide
theorem G02_03 : E (26 * 3) 9 26 3 ∧ E (3 ^ 2 * 10) 36 5 2 := by decide
theorem G02_04 : E (26 * 2) 9 52 9 ∧ E (2 ^ 2 * 10) 36 10 9 := by decide
theorem G02_05 : E (2 ^ 2 * 3) 3 4 1 ∧ 3 ^ 2 + 1 ^ 2 = 10 := by decide
theorem G02_06 : E (26 * 3 * (4 + 2 + 1)) 27 182 9 ∧ E (26 * 3 * 4) 27 104 9 := by decide
theorem G02_07 : E (104 * (2 ^ 3 - 1 ^ 3)) 27 728 27 ∧ E (104 * (2 ^ 2 + 1)) 9 520 9 := by decide
theorem G02_08 : E 2 6 1 3 ∧ E (8 * 1) 6 4 3 := by decide
theorem G02_09 : E (2 * 26 ^ 2 * 3) (9 ^ 2) 1352 27 ∧ E (4 * 26 ^ 2 * 3) (9 ^ 2) 2704 27 := by decide
theorem E01 : E (9 * 4) 3 12 1 := by decide
theorem E02 : E (6 * 5) 2 15 1 := by decide
theorem E03 : E (10 * 6) 15 4 1 ∧ E (10 * 9) 15 6 1 := by decide
theorem E04 : E (2 * 6) 3 4 1 := by decide
theorem E05 : E (2 * 12 - 3 * 3) 3 5 1 := by decide
theorem E06 : 3 * 12 = 6 ^ 2 := by decide
theorem E07 : E (4 * 3) (5 * 3) 4 5 := by decide
theorem E08 : E (3 ^ 2 + 16 ^ 2) 25 53 5 := by decide
theorem E09 : 8 * 3 * 3 * 2 = 12 ^ 2 := by decide
theorem E10 : E 12 (3 + 4 + 5) 1 1 ∧ E (3 * 4 * 5) (4 * 6) 5 2 := by decide
theorem E11 : E (6 * 4) 2 12 1 := by decide
theorem E12 : E 5 12 150 360 := by decide
theorem E13 : (3:Int)*4+4*(-3)=0 ∧ E 25 4 25 4 := by decide
theorem E14 : E (9 * 16 + 5 ^ 2) 16 169 16 := by decide
theorem E15 : E (5 ^ 2 - 3 ^ 2) 16 1 1 := by decide
theorem E16 : 25 - 16 = 9 ∧ 3 ^ 2 + 4 ^ 2 = 25 := by decide
theorem E17 : E (26 * 8) 27 208 27 ∧ E (2 * 26 * 3) 9 52 3 := by decide
theorem E18 : E (26 * (27 - 1)) 27 676 27 := by decide
theorem E19 : 7 ^ 2 * 5 = 245 ∧ 10 ^ 2 * 5 = 500 := by decide
theorem E20 : 25 * 5 = 125 ∧ 25 * 3 = 75 := by decide
theorem E21 : E (2 * 5 * 3) (2 * 5 + 2 * 3 - 5 * 3) 30 1 := by decide
theorem E22 : E (8 * 3 ^ 2) (2 ^ 2) 18 1 := by decide
theorem E23 : E (26 * (9 - 1) * 2) 9 416 9 := by decide
theorem E24 : E (1 * (1 * 1 - 0 * 0)) 6 1 6 := by decide
theorem T01 : E 150 360 5 12 := by decide
theorem T02 : 3 ^ 2 + 4 ^ 2 = 5 ^ 2 := by decide
theorem T03 : E (3 * 5 - 4 * 12) (5 * 13) (-33) 65 := by decide
theorem T04 : E (4 * 5 + 3 * 12) 65 56 65 ∧ 33 ^ 2 + 56 ^ 2 = 65 ^ 2 := by decide
theorem T05 : E (3 ^ 2 - 4 ^ 2) 25 (-7) 25 ∧ E (2 * 3 * 4) 25 24 25 := by decide
theorem T06 : E (5 + 3) 10 4 5 ∧ E (5 - 3) 10 1 5 := by decide
theorem T07 : E (1 * 3 + 2 * 1) (2 * 3 - 1 * 1) 1 1 := by decide
theorem T08 : E (-0) 6 0 1 := by decide
theorem T09 : 12 / Nat.gcd 12 3 = 4 := by decide
theorem T10 : E (4 * 3 + 0 * 4) 5 12 5 := by decide
theorem T11 : ((3:Int)-5)^2 + (4-0)^2 = 20 := by decide
theorem T12 : E (12 * 2 + 3 * (3 - 3)) 12 2 1 := by decide
theorem K01 : E (3 * 4503599627370496 - 10 * 1351079888211149) (10 * 4503599627370496) (-1) 22517998136852480 := by decide
theorem K02 : 1 ^ 2 + 2 ^ 2 = 5 := by decide
theorem K03 : 2 * 2 + 1 = 5 ∧ 2 - 1 = 1 := by decide
theorem K04 : E (3 ^ 2 - 2 * 2 ^ 2) (2 ^ 2) 1 4 := by decide
theorem K05 : E (4 * (18 + 16 + 18) - 3 * 72) 72 (-1) 9 := by decide
theorem K06 : E (8 * 1) 6 4 3 := by decide
theorem K07 : ((List.range 12).map (fun k => (-1:Int)^k)).foldl (· + ·) 0 = 0 := by decide
theorem K08 : E (7 * 3 - 32) 96 (-11) 96 ∧ E (11 * 3 - 32) 96 1 96 := by decide
theorem K09 : E (-1 * 2) (8 * 3) (-1) 12 := by decide
theorem K10 : 3 * 6 % 7 = 4 ∧ 5 * 4 % 7 = 6 := by decide
theorem K11 : E (3 + 3 + 3 + 3) 2 6 1 := by decide
theorem K12 : List.map (fun i : Int => 4*i-2) [0,1,2] = [-2,2,6] := by decide
theorem B01 : E 6 8 3 4 ∧ E (6 * 3) (8 * 2) 9 8 := by decide
theorem B02 : (11 + 3) % 12 = 2 ∧ E 2 12 60 360 := by decide
theorem B03 : E (4 * (18 + 16 + 18 + 0)) 72 26 9 := by decide
theorem B04 : 4 * 3 % 2 = 0 ∧ 5 * 5 % 12 = 1 ∧ E (4 * 3) 2 6 1 := by decide
theorem V01 : 2 * 3 = 1 + 5 ∧ 2 * 1 = 2 + 0 ∧ 2 * 5 = 3 + 7 := by decide
theorem V02 : E (35 - 9 - 14) 2 6 1 := by decide
theorem V03 : E ((-2) ^ 2 + 6 ^ 2) 4 10 1 := by decide
theorem V04 : E (2 * (3 * 4 - 0 * 1)) 6 4 1 := by decide
theorem V05 : ((1:Int)+2*3,(3:Int),(2:Int)-3) = (7,3,-1) := by decide
theorem V06 : E (3 * 2 + 2 * 3) 2 6 1 := by decide
theorem V07 : E (6 - 2) (1 - 1 + 2) 2 1 := by decide
theorem V08 : 2 + 1 = 3 ∧ 1 + 3 = 4 := by decide
theorem V09 : E ((2 - 2 + 8 - 2) ^ 2) 9 4 1 := by decide
theorem V10 : E (14 * 1 - 1 ^ 2) 1 13 1 := by decide
theorem V11 : E (1 ^ 2) (2 * 2) 1 4 := by decide
theorem V12 : E (1 ^ 2) (2 * 1) 1 2 := by decide
theorem V13 : (2:Int)*1+(-1)*2=0 ∧ 3^2+1^2=5+5 := by decide
theorem V14 : E (2 ^ 2) 1 4 1 := by decide
theorem V15 : E 6 3 2 1 ∧ E 3 3 1 1 := by decide
theorem V16 : E (2 * (3 - 1)) 2 2 1 := by decide
theorem D01 : E (25 - 16) (16 / 4) 9 4 ∧ E (9 - 2 * 4) 4 1 4 := by decide
theorem D02 : E (5 * 2 ^ 4) 1 80 1 := by decide
theorem D03 : E (3 * 4 - 2) 1 10 1 := by decide
theorem D04 : E (3 * 4 + 4) 1 16 1 := by decide
theorem D05 : E (3 - 2) (3 ^ 2) 1 9 := by decide
theorem D06 : E (3 * 2 ^ 2 * 2) 1 24 1 := by decide
theorem D07 : E 1 (3 * 2 ^ 2) 1 12 := by decide
theorem D08 : E (-6) 8 (-3) 4 := by decide
theorem D09 : E 1 (0 + 1) 1 1 := by decide
theorem D10 : E 1 (2 + 0) 1 2 := by decide
theorem D11 : E 1 (0 + 1) 1 1 ∧ E (-0) 1 0 1 := by decide
theorem D12 : E (2 * 6 * 2 ^ 2) 1 48 1 := by decide
theorem D13 : E (2 * 3 - 1) 1 5 1 ∧ E (3 - 3) 2 0 1 := by decide
theorem D14 : E (1 + 3 + 5 + 7) 4 4 1 := by decide
theorem D15 : E ((2 - 2) ^ 2 + 1) 1 1 1 := by decide
theorem D16 : E (6 * -1) 2 (-3) 1 ∧ E (6 * 1) 2 3 1 := by decide
theorem D17 : E (27 - 1) 8 13 4 ∧ E (13 - 3 * 4) 4 1 4 := by decide
theorem D18 : E (3 ^ 2 + 2 * 2 ^ 2) (2 * 3 * 2) 17 12 ∧ E (17 ^ 2 - 2 * 12 ^ 2) (12 ^ 2) 1 144 := by decide
theorem D19 : E (2 ^ 2) ((1 + 0 ^ 2) ^ 3) 4 1 := by decide
theorem D20 : E (6 * 3 - 3 ^ 2) 1 9 1 := by decide
theorem I01 : E (2 ^ 4 - 0) 4 4 1 := by decide
theorem I02 : E (3 + 2) (2 * 3) 5 6 := by decide
theorem I03 : E (24 + 12 + 4 + 1) 24 41 24 := by decide
theorem I04 : E (1 - 0 + (8 - 1)) 1 8 1 := by decide
theorem I05 : E (6 + 6 + 2) 6 7 3 := by decide
theorem I06 : E (2 * 6 - 3 - 2) 6 7 6 ∧ E (3 + 4) 6 7 6 := by decide
theorem I07 : E (1 + 9) (2 * 16) 5 16 ∧ E (5 * 3 - 16) 48 (-1) 48 := by decide
theorem I08 : E (1 + 2) (2 * 4) 3 8 ∧ E (3 * 3 - 8) 24 1 24 := by decide
theorem I09 : E (0 + 4 * 1 + 8) 3 4 1 := by decide
theorem I10 : E 26 (9 * 3) 26 27 := by decide
theorem I11 : 4 ^ 2 + 3 ^ 2 = 5 ^ 2 := by decide
theorem I12 : E (3 - 2) 6 1 6 := by decide
theorem I13 : E (3 ^ 2 + 3 + 1) 3 13 3 := by decide
theorem I14 : E (8 - 1) 8 7 8 ∧ E (7 - 8) 8 (-1) 8 := by decide
theorem I15 : (-4:Int) - 1 + 0 + 1 + 4 = 0 := by decide
theorem M01 : 1 * (2 * 1) + 2 * (1 * 1 + 3 * 1) = 10 ∧ 0 * (2 * 1) + 1 * (1 * 1 + 3 * 1) = 4 := by decide
theorem M02 : 2 * 4 - 3 * 1 = 5 := by decide
theorem M03 : (1:Int)*(3-0)-2*(0-2)=7 := by decide
theorem M04 : E (2 * 2 - 1) 3 1 1 ∧ E (2 - 2) 3 0 1 := by decide
theorem M05 : 3 + 2 * 2 = 7 ∧ 3 * 3 + 5 * 2 = 19 := by decide
theorem M06 : E (5 + 1) 2 3 1 ∧ E (2 * 5 + 2) 2 6 1 := by decide
theorem M07 : E (1 * 2 + 8) 5 2 1 ∧ E (2 * 8 - 1) 5 3 1 := by decide
theorem M08 : E (5 + 1) 2 3 1 ∧ E (5 - 1) 2 2 1 := by decide
theorem M09 : (2:Int)*(2-6)+8=0 ∧ (4:Int)*(4-6)+8=0 := by decide
theorem M10 : E (2 ^ 3 + 4 ^ 3) 2 36 1 ∧ E (-1 * 2 ^ 3 + 4 ^ 3) 2 28 1 := by decide
theorem M11 : E (3 * 3 + 1) 16 5 8 ∧ E (3 + 3) 16 3 8 := by decide
theorem M12 : E (3 * 2 + 2) 12 2 3 ∧ E (1 * 2 + 2) 12 1 3 := by decide
theorem F01 : E (8 * (3 + 17)) 2 80 1 := by decide
theorem F02 : E (8 + 4 + 2 + 1) 8 15 8 := by decide
theorem F03 : E (40 * 2 - 3 * 27) 54 (-1) 54 := by decide
theorem F04 : E (6 - 1) 6 5 6 := by decide
theorem F05 : E (16 + 32 + 24 + 8 + 1) 16 81 16 := by decide
theorem F06 : E (8 + 4 + 1) 8 13 8 := by decide
theorem F07 : E (12 - 3 + 1) 24 5 12 := by decide
theorem F08 : E (24 - 1) 48 23 48 := by decide
theorem F09 : E (1 * 5) (24 * 4) 5 96 := by decide
theorem F10 : 1 + 1 = 2 ∧ 1 + 2 = 3 ∧ 2 + 3 = 5 ∧ 3 + 5 = 8 := by decide
theorem S01 : 5 * 4 * 3 * 2 * 1 = 120 := by decide
theorem S02 : E (6 * 5 * 4 * 3 * 2) (6 * 2) 60 1 := by decide
theorem S03 : 7 * 6 * 5 = 210 := by decide
theorem S04 : E (8 * 7 * 6) (3 * 2) (21 + 35) 1 := by decide
theorem S05 : E (6 * 5) 2 (5 + 4 + 3 + 2 + 1) 1 := by decide
theorem S06 : E (2 * 6) (6 * 3) 2 3 := by decide
theorem S07 : E (2 + 2) 12 1 3 := by decide
theorem S08 : E 2 (2 + 2) 1 2 := by decide
theorem S09 : 1 * 4 - 2 * 2 = 0 := by decide
theorem S10 : E (6 * 2 ^ 2) (3 ^ 4) 8 27 := by decide
theorem S11 : E (1 + 4) (2 ^ 4) 5 16 := by decide
theorem S12 : E (3 * 4 * 3 * 6) (10 * 9 * 8) 3 10 := by decide
theorem S13 : E (3 * 3 * 1) (4 ^ 3) 9 64 := by decide
theorem S14 : E (0 * 4 + 3 + 9) 6 2 1 := by decide
theorem S15 : E (0 + 4 + 16 - 3 * 4) 3 8 3 := by decide
theorem S16 : E (0 + 3 + 4 - 3 * 2) 3 1 3 := by decide
theorem S17 : E (1 + 8 + 28 + 56 + 70) (2 ^ 8) 163 256 := by decide
theorem S18 : E (8 + 1) (2 ^ 8) 9 256 ∧ 9 * 20 < 256 := by decide
theorem P01 : [1, 2].contains 3 = false ∧ ([1, 2].bind fun x => if x = 1 then [3] else []).contains 3 = true := by decide
theorem P02 : E (1 - 2 + 4) 4 3 4 ∧ E (1 * 3) 16 3 16 := by decide
theorem P03 : ((List.range 12).map (fun k => (if (k+11)%12=0 then (3:Int) else 0) - (if k=0 then 3 else 0))).foldl (· + ·) 0 = 0 := by decide
theorem P04 : List.filter (fun p => primeTrial p && primeTrial (34 - p)) (List.range 18) = [3, 5, 11, 17] := by decide
theorem P05 : E (4 * (18 + 16 + 18)) 72 26 9 ∧ 2 * 24 - 24 = 24 := by decide
theorem R01_01 : E (1 + 2 - 3) 10 0 1 ∧ 2 ^ 54 = 18014398509481984 := by decide
theorem R01_02 : E 142857 (10 ^ 6 - 1) 1 7 := by decide
theorem R01_03 : E (7381 * 281474976710656 - 824431271071965 * 2520) (2520 * 281474976710656) 17 88664617663856640 := by decide
theorem R02_01 : List.filter (fun a => (List.range 14).any fun b => decide (0 < a ∧ 0 < b ∧ a * a + b * b = 169)) (List.range 14) = [5, 12] := by decide
theorem R02_02 : (1 + 2) ^ 2 * 2 = 18 := by decide
theorem R02_03 : E (1 + 1 + 1) (1 + 1) 3 2 := by decide
theorem R03_01 : 1000000 + 1000001 = 2000001 ∧ 2 * 1000000 = 2000000 := by decide
theorem R03_02 : (16:Int)-60+80-35=1 ∧ (-120:Int)+600-900+420=0 := by decide
theorem R03_03 : E (2 * 3 - 2 * 3) 30 0 1 := by decide
theorem R04_01 : E (4 - 4 * 1) 9 0 1 := by decide
theorem R04_02 : (2:Int)*1-3*3 = -7 ∧ E (7-11) 12 (-1) 3 := by decide
theorem R04_03 : E ((100001 - 100000) ^ 4) (100000 ^ 4) 1 (10 ^ 20) := by decide
theorem R05_01 : E (4 * (18 + 16 + 18) - 3 * 72) 72 (-1) 9 := by decide
theorem R05_02 : E (0 + 3 + 2 + 2 + 3 + 0) 2 5 1 := by decide
theorem R05_03 : E (3 ^ 2 + 4 ^ 2 - 5 ^ 2) 8 0 1 ∧ E (3 * 4) 2 6 1 := by decide
theorem R06_01 : E (2 * 2 ^ 3) 6 8 3 := by decide
theorem R06_02 : E (8 * 6) 8 6 1 := by decide
theorem R06_03 : E (26 * (4 - 1) + 26 * 1) 9 104 9 := by decide
theorem R07_01 : List.foldl (fun x x_1 => x + x_1) 0 (List.map Prod.fst ring) = 0 ∧ List.foldl (fun x x_1 => x + x_1) 0 (List.map Prod.snd ring) = 0 := by decide
theorem R07_02 : List.filter (fun n => decide (0 < n ∧ n % 12 = 0 ∧ n % 16 = 0)) (List.range 49) = [48] := by decide
theorem R07_03 : E (3 * 5 + 4 * 12) (5 * 13) 63 65 ∧ E (3 * -4 + 4 * 3) 25 0 1 := by decide
theorem R08_01 : E (4 * 5) 2 10 1 ∧ E (4 * 5 * 9) 6 30 1 := by decide
theorem R08_02 : E (14 * 3 - 64) (64 * 3) (-11) 96 ∧ E (22 * 3 - 64) (64 * 3) 1 96 ∧ E (3 - 8) 24 (-5) 24 ∧ E (9 - 8) 24 1 24 := by decide
theorem R08_03 : E (2 * (0 + 4 * 1 + 8)) 6 4 1 := by decide
theorem R09_01 : E (3 * 3 - 2 * 4) 12 1 12 := by decide
theorem R09_02 : E (11 - 10) (10 * 11) 1 110 := by decide
theorem R09_03 : E (12 + 6 + 4 + 3 - 2 * 12) 12 1 12 := by decide
theorem R10_01 : Nat.gcd 84 30 = 6 ∧ 3 * 30 - 84 = 6 := by decide
theorem R10_02 : List.filter (fun n => 3 * n % 7 == 4) (List.range 7) = [6] := by decide
theorem R10_03 : List.filter (fun n => n % 3 == 2 && n % 5 == 3) (List.range 15) = [8] := by decide
theorem R11_01 : 7 * 3 % 2 = 1 := by decide
theorem R11_02 : (8:Int)-12+6=2 ∧ (6:Int)-12+8=2 := by decide
theorem R11_03 : List.filter (fun n => 5 * n % 12 == n) (List.range 12) = [0, 3, 6, 9] := by decide
theorem R12_01 : List.filter (fun i => 4 * i == 2) (List.range 3) = [] := by decide
theorem R12_02 : List.map (fun i => i ^ 2 % 4) (List.range 4) = [0, 1, 0, 1] := by decide
theorem R12_03 : 24 - 2 * 12 = 0 ∧ 24 - 2 * 11 = 2 := by decide
end Replay
