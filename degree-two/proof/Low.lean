module
public import Cut
@[expose] public section
noncomputable section
namespace Two
set_option maxHeartbeats 6000000
set_option maxRecDepth 6000

theorem end4 (x : ℝ) (hx : 0 ≤ x) :
    0 < D 4 (x+10) - ((x+10)/4) * Q 4 (x+10) := by
  rw [show D 4 (x+10) - ((x+10)/4) * Q 4 (x+10) = (2*x^3 + 21*x^2 + 60*x + 52) / 2 by unfold D Q; ring]
  positivity
theorem end5 (x : ℝ) (hx : 0 ≤ x) :
    0 < D 5 (x+12) - ((x+12)/4) * Q 5 (x+12) := by
  rw [show D 5 (x+12) - ((x+12)/4) * Q 5 (x+12) = (2*x^3 + 27*x^2 + 88*x + 48) / 2 by unfold D Q; ring]
  positivity
theorem end6 (x : ℝ) (hx : 0 ≤ x) :
    0 < D 6 (x+16) - ((x+16)/4) * Q 6 (x+16) := by
  rw [show D 6 (x+16) - ((x+16)/4) * Q 6 (x+16) = (x^3 + 22*x^2 + 126*x + 120) / 1 by unfold D Q; ring]
  positivity
theorem end7 (x : ℝ) (hx : 0 ≤ x) :
    0 < D 7 (x+20) - ((x+20)/4) * Q 7 (x+20) := by
  rw [show D 7 (x+20) - ((x+20)/4) * Q 7 (x+20) = (x^3 + 30*x^2 + 234*x + 240) / 1 by unfold D Q; ring]
  positivity
theorem end8V (x : ℝ) (hx : 0 ≤ x) :
    0 < V 8 (x+24) - ((x+24)/4) * U 8 := by
  rw [show V 8 (x+24) - ((x+24)/4) * U 8 = (x^4 + 32*x^3 + 384*x^2 + 2042*x + 3952) / 1 by unfold V U; ring]
  positivity
theorem end8C (x : ℝ) (hx : 0 ≤ x) :
    0 < cut 8 (x+24) ((x+24)/4) := by
  rw [show cut 8 (x+24) ((x+24)/4) = (2*x^7 + 139*x^6 + 3880*x^5 + 56148*x^4 + 449777*x^3 + 1931924*x^2 + 3740704*x + 1551360) / 2 by unfold cut D Q V U pair; ring]
  positivity
theorem end9V (x : ℝ) (hx : 0 ≤ x) :
    0 < V 9 (x+30) - ((x+30)/4) * U 9 := by
  rw [show V 9 (x+30) - ((x+30)/4) * U 9 = (x^4 + 52*x^3 + 1014*x^2 + 8758*x + 27661) / 1 by unfold V U; ring]
  positivity
theorem end9C (x : ℝ) (hx : 0 ≤ x) :
    0 < cut 9 (x+30) ((x+30)/4) := by
  rw [show cut 9 (x+30) ((x+30)/4) = (2*x^7 + 205*x^6 + 8620*x^5 + 191662*x^4 + 2405029*x^3 + 16585639*x^2 + 54403376*x + 51354972) / 2 by unfold cut D Q V U pair; ring]
  positivity
theorem end10V (x : ℝ) (hx : 0 ≤ x) :
    0 < V 10 (x+36) - ((x+36)/4) * U 10 := by
  rw [show V 10 (x+36) - ((x+36)/4) * U 10 = (x^4 + 72*x^3 + 1944*x^2 + 23238*x + 101736) / 1 by unfold V U; ring]
  positivity
theorem end10C (x : ℝ) (hx : 0 ≤ x) :
    0 < cut 10 (x+36) ((x+36)/4) := by
  rw [show cut 10 (x+36) ((x+36)/4) = (x^7 + 135*x^6 + 7530*x^5 + 223390*x^4 + 3756060*x^3 + 34792308*x^2 + 153232560*x + 191289600) / 1 by unfold cut D Q V U pair; ring]
  positivity
theorem end11V (x : ℝ) (hx : 0 ≤ x) :
    0 < V 11 (x+42) - ((x+42)/4) * U 11 := by
  rw [show V 11 (x+42) - ((x+42)/4) * U 11 = (x^4 + 92*x^3 + 3174*x^2 + 48458*x + 271021) / 1 by unfold V U; ring]
  positivity
theorem end11C (x : ℝ) (hx : 0 ≤ x) :
    0 < cut 11 (x+42) ((x+42)/4) := by
  rw [show cut 11 (x+42) ((x+42)/4) = (x^7 + 167*x^6 + 11552*x^5 + 425508*x^4 + 8872861*x^3 + 101330215*x^2 + 538948790*x + 717008544) / 1 by unfold cut D Q V U pair; ring]
  positivity
theorem end12V (x : ℝ) (hx : 0 ≤ x) :
    0 < V 12 (x+48) - ((x+48)/4) * U 12 := by
  rw [show V 12 (x+48) - ((x+48)/4) * U 12 = (x^4 + 112*x^3 + 4704*x^2 + 87388*x + 594496) / 1 by unfold V U; ring]
  positivity
theorem end12C (x : ℝ) (hx : 0 ≤ x) :
    0 < cut 12 (x+48) ((x+48)/4) := by
  rw [show cut 12 (x+48) ((x+48)/4) = (2*x^7 + 397*x^6 + 32656*x^5 + 1428760*x^4 + 35242690*x^3 + 470674456*x^2 + 2817622976*x + 3082533888) / 2 by unfold cut D Q V U pair; ring]
  positivity
theorem end13V (x : ℝ) (hx : 0 ≤ x) :
    0 < V 13 (x+54) - ((x+54)/4) * U 13 := by
  rw [show V 13 (x+54) - ((x+54)/4) * U 13 = (x^4 + 132*x^3 + 6534*x^2 + 142992*x + 1145097) / 1 by unfold V U; ring]
  positivity
theorem end13C (x : ℝ) (hx : 0 ≤ x) :
    0 < cut 13 (x+54) ((x+54)/4) := by
  rw [show cut 13 (x+54) ((x+54)/4) = (2*x^7 + 459*x^6 + 43620*x^5 + 2199278*x^4 + 62119812*x^3 + 934258239*x^2 + 5923722564*x + 1975368060) / 2 by unfold cut D Q V U pair; ring]
  positivity
theorem end14V (x : ℝ) (hx : 0 ≤ x) :
    0 < V 14 (x+62) - ((x+62)/4) * U 14 := by
  rw [show V 14 (x+62) - ((x+62)/4) * U 14 = (x^4 + 160*x^3 + 9600*x^2 + 254740*x + 2481880) / 1 by unfold V U; ring]
  positivity
theorem end14C (x : ℝ) (hx : 0 ≤ x) :
    0 < cut 14 (x+62) ((x+62)/4) := by
  rw [show cut 14 (x+62) ((x+62)/4) = (x^7 + 274*x^6 + 31154*x^5 + 1883736*x^4 + 64012810*x^3 + 1165342820*x^2 + 9125117720*x + 6773983920) / 1 by unfold cut D Q V U pair; ring]
  positivity
theorem end15V (x : ℝ) (hx : 0 ≤ x) :
    0 < V 15 (x+70) - ((x+70)/4) * U 15 := by
  rw [show V 15 (x+70) - ((x+70)/4) * U 15 = (x^4 + 188*x^3 + 13254*x^2 + 413312*x + 4741081) / 1 by unfold V U; ring]
  positivity
theorem end15C (x : ℝ) (hx : 0 ≤ x) :
    0 < cut 15 (x+70) ((x+70)/4) := by
  rw [show cut 15 (x+70) ((x+70)/4) = (x^7 + 318*x^6 + 41996*x^5 + 2950880*x^4 + 116536875*x^3 + 2463266062*x^2 + 22277829606*x + 16306071132) / 1 by unfold cut D Q V U pair; ring]
  positivity
