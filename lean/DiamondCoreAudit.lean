import DiamondCore
open DiamondChainCore

def main : IO Unit := do
  for m in List.range 262144 do
    if admissible m && count m == 11 then
      for v in verts do
        if bad m v then
          IO.println s!"{m},{v}"
