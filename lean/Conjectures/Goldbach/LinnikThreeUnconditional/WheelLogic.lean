import Conjectures.Goldbach.LinnikThreeUnconditional.Wheel07

-- R124Port.WheelOps
section
namespace R124.Paper.Capsule

def smallBits : Nat := 0x808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac

def trial (n : Nat) := (2 ≤ n) && ((List.range 38).all (fun k =>
    (n ≤ k+2) || (n % (k+2) != 0)))

def recognized (n : Nat) : Bool :=
  (2 < n) && (n ≤ 2097152) &&
    (if n ≤ 1450 then smallBits.testBit n else n.gcd wheel == 1)

def checkSieve : Bool :=
  (List.range 1451).all (fun k => (!smallBits.testBit k || trial k) &&
    ((k < 2) || (k.gcd wheel != 1)))

set_option maxRecDepth 16000 in
theorem sieve_ok : checkSieve = true := by decide +kernel

def top (l : List Nat) := (l.map fun a => a-1).prod
def bottom (l : List Nat) := (l.map fun a => a-2).prod
def volume (k : Nat) := (65536-k)*(43974500+k)
def cover (k v : Nat) (l : List Nat) : Bool :=
  if k ≤ 65536 then
    (l.all recognized) && (l.prod % stock.gcd (2^k-1) == 0) &&
    (volume k * top l ≤ v * bottom l)
  else v == 0

def goodList : Nat → List Nat → List (List Nat) → Bool
  | _, [], [] => true
  | k, v::vs, l::ls => cover k v l && goodList (k+24) vs ls
  | _, _, _ => false

def checks (k : Nat) (vs : List Nat) (ls : List (List Nat)) (n : Nat) : Bool :=
  (vs.length == n) && goodList k vs ls

end R124.Paper.Capsule
end

-- R124Port.WheelTest
section
namespace R124.Paper.Capsule
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep0 : sweep 0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep1 : sweep 1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep2 : sweep 2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep3 : sweep 3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep4 : sweep 4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep5 : sweep 5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep6 : sweep 6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep7 : sweep 7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep8 : sweep 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep9 : sweep 9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep10 : sweep 10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep11 : sweep 11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep12 : sweep 12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep13 : sweep 13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep14 : sweep 14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep15 : sweep 15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep16 : sweep 16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep17 : sweep 17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep18 : sweep 18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep19 : sweep 19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep20 : sweep 20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep21 : sweep 21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep22 : sweep 22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep23 : sweep 23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep24 : sweep 24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep25 : sweep 25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep26 : sweep 26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep27 : sweep 27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep28 : sweep 28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep29 : sweep 29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep30 : sweep 30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep31 : sweep 31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep32 : sweep 32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep33 : sweep 33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep34 : sweep 34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep35 : sweep 35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep36 : sweep 36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep37 : sweep 37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep38 : sweep 38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep39 : sweep 39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep40 : sweep 40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep41 : sweep 41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep42 : sweep 42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep43 : sweep 43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep44 : sweep 44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep45 : sweep 45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep46 : sweep 46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep47 : sweep 47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep48 : sweep 48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep49 : sweep 49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep50 : sweep 50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep51 : sweep 51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep52 : sweep 52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep53 : sweep 53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep54 : sweep 54 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep55 : sweep 55 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep56 : sweep 56 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep57 : sweep 57 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep58 : sweep 58 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep59 : sweep 59 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep60 : sweep 60 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep61 : sweep 61 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep62 : sweep 62 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep63 : sweep 63 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem sweep_all {i : Nat} (h : i < 64) : sweep i = true := by
  by_cases w : i = 0
  · subst i; exact sweep0
  by_cases w : i = 1
  · subst i; exact sweep1
  by_cases w : i = 2
  · subst i; exact sweep2
  by_cases w : i = 3
  · subst i; exact sweep3
  by_cases w : i = 4
  · subst i; exact sweep4
  by_cases w : i = 5
  · subst i; exact sweep5
  by_cases w : i = 6
  · subst i; exact sweep6
  by_cases w : i = 7
  · subst i; exact sweep7
  by_cases w : i = 8
  · subst i; exact sweep8
  by_cases w : i = 9
  · subst i; exact sweep9
  by_cases w : i = 10
  · subst i; exact sweep10
  by_cases w : i = 11
  · subst i; exact sweep11
  by_cases w : i = 12
  · subst i; exact sweep12
  by_cases w : i = 13
  · subst i; exact sweep13
  by_cases w : i = 14
  · subst i; exact sweep14
  by_cases w : i = 15
  · subst i; exact sweep15
  by_cases w : i = 16
  · subst i; exact sweep16
  by_cases w : i = 17
  · subst i; exact sweep17
  by_cases w : i = 18
  · subst i; exact sweep18
  by_cases w : i = 19
  · subst i; exact sweep19
  by_cases w : i = 20
  · subst i; exact sweep20
  by_cases w : i = 21
  · subst i; exact sweep21
  by_cases w : i = 22
  · subst i; exact sweep22
  by_cases w : i = 23
  · subst i; exact sweep23
  by_cases w : i = 24
  · subst i; exact sweep24
  by_cases w : i = 25
  · subst i; exact sweep25
  by_cases w : i = 26
  · subst i; exact sweep26
  by_cases w : i = 27
  · subst i; exact sweep27
  by_cases w : i = 28
  · subst i; exact sweep28
  by_cases w : i = 29
  · subst i; exact sweep29
  by_cases w : i = 30
  · subst i; exact sweep30
  by_cases w : i = 31
  · subst i; exact sweep31
  by_cases w : i = 32
  · subst i; exact sweep32
  by_cases w : i = 33
  · subst i; exact sweep33
  by_cases w : i = 34
  · subst i; exact sweep34
  by_cases w : i = 35
  · subst i; exact sweep35
  by_cases w : i = 36
  · subst i; exact sweep36
  by_cases w : i = 37
  · subst i; exact sweep37
  by_cases w : i = 38
  · subst i; exact sweep38
  by_cases w : i = 39
  · subst i; exact sweep39
  by_cases w : i = 40
  · subst i; exact sweep40
  by_cases w : i = 41
  · subst i; exact sweep41
  by_cases w : i = 42
  · subst i; exact sweep42
  by_cases w : i = 43
  · subst i; exact sweep43
  by_cases w : i = 44
  · subst i; exact sweep44
  by_cases w : i = 45
  · subst i; exact sweep45
  by_cases w : i = 46
  · subst i; exact sweep46
  by_cases w : i = 47
  · subst i; exact sweep47
  by_cases w : i = 48
  · subst i; exact sweep48
  by_cases w : i = 49
  · subst i; exact sweep49
  by_cases w : i = 50
  · subst i; exact sweep50
  by_cases w : i = 51
  · subst i; exact sweep51
  by_cases w : i = 52
  · subst i; exact sweep52
  by_cases w : i = 53
  · subst i; exact sweep53
  by_cases w : i = 54
  · subst i; exact sweep54
  by_cases w : i = 55
  · subst i; exact sweep55
  by_cases w : i = 56
  · subst i; exact sweep56
  by_cases w : i = 57
  · subst i; exact sweep57
  by_cases w : i = 58
  · subst i; exact sweep58
  by_cases w : i = 59
  · subst i; exact sweep59
  by_cases w : i = 60
  · subst i; exact sweep60
  by_cases w : i = 61
  · subst i; exact sweep61
  by_cases w : i = 62
  · subst i; exact sweep62
  by_cases w : i = 63
  · subst i; exact sweep63
  omega
end R124.Paper.Capsule
end
