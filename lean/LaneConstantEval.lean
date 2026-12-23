/- The values of `laneSeq` and the distinct-sum counts at six small sizes, for `../synthesis/lane_constant_check.py`.
   Run: LEAN_PATH=<folder with LaneConstant.olean and its imports> lean -M 4000 LaneConstantEval.lean -/
import LaneConstant
open E34OE E34LaneConstant E34DigitRecurrence
def cases : List (Nat × Nat) := [(1,2),(1,3),(1,4),(2,2),(2,3),(3,2)]
#eval cases.map (fun (K, M) => (K, M, (List.range (2 * 3 ^ K * M)).map (laneSeq K M)))
#eval cases.map (fun (K, M) => (K, M, distinctSumCount (2 * 3 ^ K * M) (laneSeq K M), (pair K).1))
