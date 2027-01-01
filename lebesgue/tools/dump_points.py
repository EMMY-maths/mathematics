# Runs the outside verifier's body builders (in an offline container) to dump integer point lists.
import importlib.util, json, sys
vdir, header_json, out = sys.argv[1], sys.argv[2], sys.argv[3]
spec = importlib.util.spec_from_file_location("v2", vdir + "/verify2.py")
v2 = importlib.util.module_from_spec(spec); spec.loader.exec_module(v2)
V = v2.load_correia(vdir + "/correia/verify.py")
hdr = json.load(open(header_json))
res = {"base": [V.grid(n) for n in (0, 3, 5, 7)], "bodies": []}
for b in hdr["bodies"]:
    d = v2.build_body(V, b, None)
    res["bodies"].append({"spec": b, "label": d["label"], "pts": d["pts"]})
json.dump(res, open(out, "w"))
print("ok", len(res["bodies"]))
