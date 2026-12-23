import AllUpperHeader
import AllUpperPart1
import AllUpperPart2
import AllUpperPart3
import AllUpperPart4

/-! Auto-generated end-to-end driver by `gen_end2end_lean.py` from `cert_C_6d_3neg.json`.
    Scope: ALL (S_n) | Target: <= 4378500 / 10^7 = 0.4378500
    Verified leaves: 367 across 4 parts (37 chunks, total bins: 774976, max UB: 0.4378495)
    ZERO AnalyticBridge, ZERO Mathlib, ZERO Real, ZERO sorry, ZERO native_decide. -/

set_option maxHeartbeats 16000000
set_option maxRecDepth 200000
set_option autoImplicit false

namespace E34AllUpper
open E34OE E34FK E34Cert E34Phi E34EndToEnd

noncomputable def allChunks : List (List (List Int × List Int × LeafAll)) := [chunk0, chunk1, chunk2, chunk3, chunk4, chunk5, chunk6, chunk7, chunk8, chunk9, chunk10, chunk11, chunk12, chunk13, chunk14, chunk15, chunk16, chunk17, chunk18, chunk19, chunk20, chunk21, chunk22, chunk23, chunk24, chunk25, chunk26, chunk27, chunk28, chunk29, chunk30, chunk31, chunk32, chunk33, chunk34, chunk35, chunk36]
noncomputable def certTree : DyadicTree := (.split 0 (.leaf 0) (.split 3 (.split 2 (.split 0 (.split 1 (.leaf 1) (.leaf 2)) (.split 1 (.split 5 (.leaf 3) (.leaf 4)) (.leaf 5))) (.split 0 (.split 1 (.split 5 (.leaf 6) (.leaf 7)) (.leaf 8)) (.split 1 (.split 5 (.split 4 (.leaf 9) (.split 0 (.split 2 (.split 1 (.split 3 (.leaf 10) (.split 4 (.split 2 (.split 5 (.leaf 11) (.split 1 (.split 0 (.leaf 12) (.split 3 (.leaf 13) (.split 4 (.leaf 14) (.split 1 (.split 5 (.leaf 15) (.split 0 (.leaf 16) (.split 3 (.leaf 17) (.split 2 (.leaf 18) (.split 4 (.leaf 19) (.split 0 (.split 1 (.leaf 20) (.leaf 21)) (.split 1 (.split 5 (.leaf 22) (.split 3 (.leaf 23) (.split 2 (.leaf 24) (.split 4 (.split 0 (.split 1 (.split 5 (.leaf 25) (.leaf 26)) (.leaf 27)) (.split 1 (.split 5 (.leaf 28) (.leaf 29)) (.leaf 30))) (.leaf 31))))) (.leaf 32)))))))) (.leaf 33))))) (.leaf 34))) (.split 0 (.leaf 35) (.split 5 (.leaf 36) (.split 1 (.split 3 (.leaf 37) (.split 4 (.leaf 38) (.split 0 (.split 1 (.leaf 39) (.leaf 40)) (.split 1 (.split 5 (.leaf 41) (.split 3 (.leaf 42) (.split 2 (.split 4 (.leaf 43) (.split 0 (.split 1 (.split 5 (.leaf 44) (.leaf 45)) (.leaf 46)) (.split 1 (.split 5 (.leaf 47) (.split 3 (.leaf 48) (.split 4 (.split 2 (.split 0 (.split 1 (.leaf 49) (.leaf 50)) (.leaf 51)) (.leaf 52)) (.leaf 53)))) (.leaf 54)))) (.leaf 55)))) (.leaf 56))))) (.leaf 57))))) (.split 2 (.leaf 58) (.leaf 59)))) (.leaf 60)) (.leaf 61)) (.split 2 (.split 1 (.split 3 (.leaf 62) (.split 4 (.split 2 (.split 5 (.leaf 63) (.split 1 (.split 3 (.leaf 64) (.split 0 (.split 4 (.leaf 65) (.split 1 (.split 5 (.leaf 66) (.split 3 (.leaf 67) (.split 2 (.leaf 68) (.split 4 (.leaf 69) (.split 0 (.split 1 (.split 5 (.leaf 70) (.leaf 71)) (.leaf 72)) (.leaf 73)))))) (.leaf 74))) (.leaf 75))) (.leaf 76))) (.split 5 (.leaf 77) (.split 1 (.split 3 (.leaf 78) (.split 4 (.leaf 79) (.split 0 (.split 1 (.split 5 (.leaf 80) (.split 3 (.leaf 81) (.split 4 (.leaf 82) (.leaf 83)))) (.leaf 84)) (.leaf 85)))) (.leaf 86)))) (.leaf 87))) (.leaf 88)) (.leaf 89)))) (.split 4 (.leaf 90) (.split 0 (.split 2 (.split 1 (.split 3 (.leaf 91) (.split 4 (.split 2 (.split 5 (.split 1 (.split 0 (.leaf 92) (.split 3 (.leaf 93) (.split 4 (.leaf 94) (.split 1 (.split 5 (.split 0 (.leaf 95) (.split 3 (.leaf 96) (.split 2 (.leaf 97) (.split 4 (.leaf 98) (.split 1 (.split 0 (.split 5 (.leaf 99) (.leaf 100)) (.split 5 (.split 3 (.leaf 101) (.split 2 (.leaf 102) (.split 4 (.split 0 (.split 1 (.split 5 (.leaf 103) (.leaf 104)) (.leaf 105)) (.split 1 (.split 5 (.leaf 106) (.leaf 107)) (.leaf 108))) (.leaf 109)))) (.leaf 110))) (.split 0 (.leaf 111) (.split 5 (.split 2 (.leaf 112) (.split 3 (.leaf 113) (.leaf 114))) (.leaf 115)))))))) (.leaf 116)) (.split 5 (.split 0 (.leaf 117) (.leaf 118)) (.leaf 119)))))) (.leaf 120)) (.leaf 121)) (.split 5 (.split 1 (.split 0 (.leaf 122) (.split 3 (.leaf 123) (.split 4 (.leaf 124) (.split 1 (.split 0 (.split 5 (.leaf 125) (.leaf 126)) (.split 5 (.split 3 (.leaf 127) (.split 2 (.split 4 (.leaf 128) (.split 1 (.split 0 (.split 5 (.split 3 (.leaf 129) (.leaf 130)) (.leaf 131)) (.split 5 (.split 3 (.leaf 132) (.split 4 (.split 2 (.split 1 (.split 0 (.leaf 133) (.leaf 134)) (.split 0 (.leaf 135) (.leaf 136))) (.leaf 137)) (.leaf 138))) (.leaf 139))) (.split 0 (.leaf 140) (.split 5 (.leaf 141) (.leaf 142))))) (.leaf 143))) (.leaf 144))) (.split 5 (.split 0 (.leaf 145) (.leaf 146)) (.leaf 147)))))) (.leaf 148)) (.leaf 149))) (.split 2 (.leaf 150) (.leaf 151)))) (.leaf 152)) (.leaf 153)) (.split 2 (.split 1 (.split 3 (.leaf 154) (.split 4 (.split 2 (.split 5 (.split 1 (.split 3 (.leaf 155) (.split 0 (.split 4 (.leaf 156) (.split 1 (.split 5 (.split 3 (.leaf 157) (.split 2 (.leaf 158) (.split 4 (.leaf 159) (.split 0 (.split 1 (.split 5 (.leaf 160) (.leaf 161)) (.leaf 162)) (.leaf 163))))) (.leaf 164)) (.leaf 165))) (.leaf 166))) (.leaf 167)) (.leaf 168)) (.split 1 (.split 5 (.split 3 (.leaf 169) (.split 4 (.leaf 170) (.split 0 (.split 1 (.split 5 (.split 3 (.leaf 171) (.split 4 (.leaf 172) (.leaf 173))) (.leaf 174)) (.leaf 175)) (.leaf 176)))) (.leaf 177)) (.leaf 178))) (.leaf 179))) (.leaf 180)) (.leaf 181))))) (.leaf 182)))) (.split 2 (.split 0 (.split 1 (.leaf 183) (.leaf 184)) (.split 1 (.split 5 (.leaf 185) (.split 4 (.leaf 186) (.leaf 187))) (.leaf 188))) (.split 0 (.split 1 (.split 5 (.leaf 189) (.leaf 190)) (.leaf 191)) (.split 1 (.split 5 (.split 4 (.leaf 192) (.split 0 (.split 2 (.split 1 (.split 3 (.split 4 (.split 2 (.split 1 (.split 5 (.leaf 193) (.split 0 (.leaf 194) (.split 3 (.split 4 (.leaf 195) (.split 1 (.split 5 (.leaf 196) (.split 0 (.leaf 197) (.split 3 (.split 2 (.leaf 198) (.split 4 (.leaf 199) (.split 0 (.split 1 (.leaf 200) (.leaf 201)) (.split 1 (.split 5 (.leaf 202) (.split 3 (.split 2 (.leaf 203) (.split 4 (.split 0 (.split 5 (.leaf 204) (.split 1 (.leaf 205) (.leaf 206))) (.split 1 (.split 5 (.leaf 207) (.leaf 208)) (.leaf 209))) (.leaf 210))) (.leaf 211))) (.split 5 (.leaf 212) (.split 3 (.leaf 213) (.leaf 214))))))) (.leaf 215)))) (.split 0 (.leaf 216) (.leaf 217)))) (.leaf 218)))) (.leaf 219)) (.split 0 (.leaf 220) (.split 1 (.split 5 (.leaf 221) (.split 3 (.split 4 (.leaf 222) (.split 0 (.split 1 (.leaf 223) (.leaf 224)) (.split 1 (.split 5 (.leaf 225) (.split 3 (.split 2 (.split 4 (.leaf 226) (.split 0 (.split 1 (.split 5 (.leaf 227) (.leaf 228)) (.leaf 229)) (.split 1 (.split 5 (.leaf 230) (.split 3 (.split 4 (.split 2 (.split 0 (.split 5 (.leaf 231) (.leaf 232)) (.split 5 (.leaf 233) (.leaf 234))) (.leaf 235)) (.leaf 236)) (.leaf 237))) (.split 5 (.leaf 238) (.leaf 239))))) (.leaf 240)) (.leaf 241))) (.split 3 (.leaf 242) (.leaf 243))))) (.leaf 244))) (.leaf 245)))) (.split 2 (.leaf 246) (.leaf 247))) (.leaf 248)) (.leaf 249)) (.leaf 250)) (.split 2 (.split 1 (.split 3 (.split 4 (.split 2 (.split 1 (.split 5 (.leaf 251) (.split 3 (.split 0 (.split 4 (.leaf 252) (.split 1 (.split 5 (.leaf 253) (.split 3 (.split 2 (.leaf 254) (.split 4 (.leaf 255) (.split 0 (.split 1 (.split 5 (.leaf 256) (.leaf 257)) (.leaf 258)) (.leaf 259)))) (.leaf 260))) (.leaf 261))) (.leaf 262)) (.leaf 263))) (.leaf 264)) (.split 1 (.split 5 (.leaf 265) (.split 3 (.split 4 (.leaf 266) (.split 0 (.split 1 (.split 5 (.leaf 267) (.split 3 (.split 4 (.leaf 268) (.leaf 269)) (.leaf 270))) (.leaf 271)) (.leaf 272))) (.leaf 273))) (.leaf 274))) (.leaf 275)) (.leaf 276)) (.leaf 277)) (.leaf 278)))) (.split 4 (.leaf 279) (.split 0 (.split 2 (.split 1 (.split 3 (.split 4 (.split 2 (.split 1 (.split 5 (.split 0 (.leaf 280) (.split 3 (.split 4 (.leaf 281) (.split 1 (.split 5 (.split 0 (.leaf 282) (.split 3 (.split 2 (.leaf 283) (.split 4 (.leaf 284) (.split 1 (.split 0 (.leaf 285) (.split 5 (.split 2 (.leaf 286) (.split 3 (.split 4 (.split 0 (.split 1 (.leaf 287) (.leaf 288)) (.split 1 (.split 5 (.leaf 289) (.leaf 290)) (.leaf 291))) (.leaf 292)) (.leaf 293))) (.leaf 294))) (.split 5 (.split 0 (.leaf 295) (.leaf 296)) (.leaf 297))))) (.leaf 298))) (.leaf 299)) (.split 5 (.split 0 (.leaf 300) (.split 3 (.leaf 301) (.leaf 302))) (.leaf 303)))) (.leaf 304))) (.leaf 305)) (.split 5 (.leaf 306) (.leaf 307))) (.split 1 (.split 5 (.split 0 (.leaf 308) (.split 3 (.split 4 (.leaf 309) (.split 1 (.split 0 (.leaf 310) (.split 5 (.split 3 (.split 2 (.split 4 (.leaf 311) (.split 1 (.split 0 (.leaf 312) (.split 5 (.split 3 (.split 4 (.split 2 (.split 1 (.split 0 (.leaf 313) (.leaf 314)) (.leaf 315)) (.leaf 316)) (.leaf 317)) (.leaf 318)) (.leaf 319))) (.split 0 (.leaf 320) (.split 5 (.leaf 321) (.leaf 322))))) (.leaf 323)) (.leaf 324)) (.leaf 325))) (.split 5 (.split 0 (.leaf 326) (.split 3 (.leaf 327) (.leaf 328))) (.leaf 329)))) (.leaf 330))) (.leaf 331)) (.leaf 332))) (.split 2 (.leaf 333) (.leaf 334))) (.leaf 335)) (.leaf 336)) (.leaf 337)) (.split 2 (.split 1 (.split 3 (.split 4 (.split 2 (.split 1 (.split 5 (.split 3 (.split 0 (.split 4 (.leaf 338) (.split 1 (.split 5 (.split 3 (.split 2 (.leaf 339) (.split 4 (.leaf 340) (.split 0 (.split 1 (.split 5 (.leaf 341) (.leaf 342)) (.leaf 343)) (.leaf 344)))) (.leaf 345)) (.leaf 346)) (.leaf 347))) (.leaf 348)) (.leaf 349)) (.leaf 350)) (.leaf 351)) (.split 1 (.split 5 (.split 3 (.split 4 (.leaf 352) (.split 0 (.split 1 (.split 5 (.split 3 (.split 4 (.leaf 353) (.leaf 354)) (.leaf 355)) (.leaf 356)) (.leaf 357)) (.leaf 358))) (.leaf 359)) (.leaf 360)) (.leaf 361))) (.leaf 362)) (.leaf 363)) (.leaf 364)) (.leaf 365))))) (.leaf 366))))))

theorem h_cover : treeMatchesBoxes certTree certHeader.root_lo certHeader.root_hi (allChunks.flatten.map fun x => (x.1, x.2.1)) = some [] := by decide +kernel

theorem h_all_chunks : ∀ ch ∈ allChunks, checkChunkAll certHeader ch = true := by
  intro ch hch
  simp only [allChunks, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h_chunk0
  · exact h_chunk1
  · exact h_chunk2
  · exact h_chunk3
  · exact h_chunk4
  · exact h_chunk5
  · exact h_chunk6
  · exact h_chunk7
  · exact h_chunk8
  · exact h_chunk9
  · exact h_chunk10
  · exact h_chunk11
  · exact h_chunk12
  · exact h_chunk13
  · exact h_chunk14
  · exact h_chunk15
  · exact h_chunk16
  · exact h_chunk17
  · exact h_chunk18
  · exact h_chunk19
  · exact h_chunk20
  · exact h_chunk21
  · exact h_chunk22
  · exact h_chunk23
  · exact h_chunk24
  · exact h_chunk25
  · exact h_chunk26
  · exact h_chunk27
  · exact h_chunk28
  · exact h_chunk29
  · exact h_chunk30
  · exact h_chunk31
  · exact h_chunk32
  · exact h_chunk33
  · exact h_chunk34
  · exact h_chunk35
  · exact h_chunk36

/-- **Unconditional End-to-End Core Lean 4 `ALL` Upper Bound (ZERO `AnalyticBridge`).** -/
theorem all_upper_bound :
    ∃ C : Nat, ∀ (n : Nat) (π : Nat → Nat),
      IsPerm n π →
      10000000 * distinctSumCount n π ≤ 4378500 * (n * n) + C * n :=
  all_end_to_end certHeader certRoots certTree allChunks h_header h_roots h_cover h_all_chunks

#print axioms all_upper_bound

end E34AllUpper
