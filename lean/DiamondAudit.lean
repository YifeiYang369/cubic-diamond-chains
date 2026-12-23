import DiamondTransfer
open DiamondChainCore

def diamondNeighbors (k v : Nat) : List Nat :=
  if v < 18 then
    nbr v ++ (if v = 0 then [if k = 0 then 2 else 18]
              else if v = 2 then [if k = 0 then 0 else 18 + 4*(k-1) + 3]
              else [])
  else
    let i := (v-18)/4
    let pos := (v-18)%4
    let a := 18+4*i
    if i < k then
      match pos with
      | 0 => [a+1,a+2,if i=0 then 0 else 18+4*(i-1)+3]
      | 1 => [a,a+2,a+3]
      | 2 => [a,a+1,a+3]
      | 3 => [a+1,a+2,if i+1=k then 2 else 18+4*(i+1)]
      | _ => []
    else []

def main : IO Unit := do
  for k in [0,1,2,3,4,5] do
    for v in List.range (18+4*k) do
      for u in diamondNeighbors k v do
        IO.println s!"{k},{v},{u}"
