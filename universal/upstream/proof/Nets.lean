module
public import Digits
@[expose] public section
open Finset PowerSeries
open scoped Classical
namespace Boundary.Cubic
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
def dense : Net 6 := fun i => match i.val with
  | 0 => [3, 4, 5]
  | 1 => [3, 4, 5]
  | 2 => [3, 4, 5]
  | 3 => [0, 1, 2]
  | 4 => [0, 1, 2]
  | 5 => [0, 1, 2]
  | _ => []
theorem denseOK : checkNet dense 3 := by unfold checkNet;decide +kernel
lemma denseFour : obs dense 4 = 3186 := by decide +kernel
lemma denseSix : obs dense 6 = 124146 := by decide +kernel
def seed : Net 19 := fun i => match i.val with
  | 0 => [10]
  | 1 => [18, 10]
  | 2 => [10, 11, 13]
  | 3 => [11, 12, 14]
  | 4 => [12, 13, 15]
  | 5 => [13, 14, 16]
  | 6 => [14, 15, 17]
  | 7 => [15, 16, 18]
  | 8 => [16, 17, 12]
  | 9 => [17, 18, 11]
  | 10 => [0, 1, 2]
  | 11 => [2, 3, 9]
  | 12 => [3, 4, 8]
  | 13 => [2, 4, 5]
  | 14 => [3, 5, 6]
  | 15 => [4, 6, 7]
  | 16 => [5, 7, 8]
  | 17 => [6, 8, 9]
  | 18 => [1, 7, 9]
  | _ => []
theorem seedOK : checkNet seed 10 := by unfold checkNet;decide +kernel
lemma seedFour : obs seed 4 = 9054 := by decide +kernel
lemma seedSix : obs seed 6 = 382978 := by decide +kernel
def bulk : Net 18 := fun i => match i.val with
  | 0 => [9, 10, 12]
  | 1 => [10, 11, 13]
  | 2 => [11, 12, 14]
  | 3 => [12, 13, 15]
  | 4 => [13, 14, 16]
  | 5 => [14, 15, 17]
  | 6 => [15, 16, 9]
  | 7 => [16, 17, 10]
  | 8 => [17, 9, 11]
  | 9 => [0, 6, 8]
  | 10 => [0, 1, 7]
  | 11 => [1, 2, 8]
  | 12 => [0, 2, 3]
  | 13 => [1, 3, 4]
  | 14 => [2, 4, 5]
  | 15 => [3, 5, 6]
  | 16 => [4, 6, 7]
  | 17 => [5, 7, 8]
  | _ => []
theorem bulkOK : checkNet bulk 9 := by unfold checkNet;decide +kernel
lemma bulkFour : obs bulk 4 = 9774 := by decide +kernel
lemma bulkSix : obs bulk 6 = 428562 := by decide +kernel
def fill : Net 24 := fun i => match i.val with
  | 0 => [12, 13, 15]
  | 1 => [13, 14, 16]
  | 2 => [14, 15, 17]
  | 3 => [15, 16, 18]
  | 4 => [16, 17, 19]
  | 5 => [17, 18, 20]
  | 6 => [18, 19, 21]
  | 7 => [19, 20, 22]
  | 8 => [20, 21, 23]
  | 9 => [21, 22, 12]
  | 10 => [22, 23, 13]
  | 11 => [23, 12, 14]
  | 12 => [0, 9, 11]
  | 13 => [0, 1, 10]
  | 14 => [1, 2, 11]
  | 15 => [0, 2, 3]
  | 16 => [1, 3, 4]
  | 17 => [2, 4, 5]
  | 18 => [3, 5, 6]
  | 19 => [4, 6, 7]
  | 20 => [5, 7, 8]
  | 21 => [6, 8, 9]
  | 22 => [7, 9, 10]
  | 23 => [8, 10, 11]
  | _ => []
theorem fillOK : checkNet fill 12 := by unfold checkNet;decide +kernel
lemma fillFour : obs fill 4 = 13032 := by decide +kernel
lemma fillSix : obs fill 6 = 571464 := by decide +kernel
noncomputable section
def denseG := graph dense 3 denseOK
lemma denseSize : denseG.size = 9 := by
  rw [denseG,netSize,show ((List.finRange 6).map fun i => (dense i).length).sum=18 by decide +kernel]
  norm_num
lemma denseFull : denseG.Full 3 := by
  simp only [Board.Full,denseG,deg_net]
  decide +kernel
lemma denseCost2 : coeff 2 (denseG.loss 3) = 72 := by
  rw [Board.toFour,denseSize,denseG,obsCorrect,denseFour]
  norm_num
lemma denseCost4 : coeff 4 (denseG.loss 3) = 18792 := by
  rw [Board.toSix,denseSize,denseG,obsCorrect,denseSix]
  norm_num
def seedG := graph seed 10 seedOK
lemma seedSize : seedG.size = 27 := by
  rw [seedG,netSize,show ((List.finRange 19).map fun i => (seed i).length).sum=54 by decide +kernel]
  norm_num
lemma seedPins : seedG.Pins 3 := by
  refine ⟨0,1,by decide,rfl,?_,?_,?_⟩
  · rw [seedG,deg_net];decide
  · rw [seedG,deg_net];decide
  simp only [seedG,deg_net]
  decide +kernel
lemma seedCap : seedG.Cap 3 := by
  simp only [Board.Cap,seedG,deg_net]
  decide +kernel
lemma seedCost2 : coeff 2 (seedG.loss 3) = 720 := by
  rw [Board.toFour,seedSize,seedG,obsCorrect,seedFour]
  norm_num
lemma seedCost4 : coeff 4 (seedG.loss 3) = 45836 := by
  rw [Board.toSix,seedSize,seedG,obsCorrect,seedSix]
  norm_num
def bulkG := graph bulk 9 bulkOK
lemma bulkSize : bulkG.size = 27 := by
  rw [bulkG,netSize,show ((List.finRange 18).map fun i => (bulk i).length).sum=54 by decide +kernel]
  norm_num
lemma bulkFull : bulkG.Full 3 := by
  simp only [Board.Full,bulkG,deg_net]
  decide +kernel
lemma bulkCost2 : coeff 2 (bulkG.loss 3) = 0 := by
  rw [Board.toFour,bulkSize,bulkG,obsCorrect,bulkFour]
  norm_num
lemma bulkCost4 : coeff 4 (bulkG.loss 3) = 252 := by
  rw [Board.toSix,bulkSize,bulkG,obsCorrect,bulkSix]
  norm_num
def fillG := graph fill 12 fillOK
lemma fillSize : fillG.size = 36 := by
  rw [fillG,netSize,show ((List.finRange 24).map fun i => (fill i).length).sum=72 by decide +kernel]
  norm_num
lemma fillFull : fillG.Full 3 := by
  simp only [Board.Full,fillG,deg_net]
  decide +kernel
lemma fillCost2 : coeff 2 (fillG.loss 3) = 0 := by
  rw [Board.toFour,fillSize,fillG,obsCorrect,fillFour]
  norm_num
lemma fillCost4 : coeff 4 (fillG.loss 3) = 288 := by
  rw [Board.toSix,fillSize,fillG,obsCorrect,fillSix]
  norm_num
