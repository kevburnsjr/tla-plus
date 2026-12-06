run:
	@java -XX:+UseParallelGC -cp ../../tla2tools.jar pcal.trans spec.tla
	@../../bin/tlafmt --in-place spec.tla
	@java -XX:+UseParallelGC -cp ../../tla2tools.jar tlc2.TLC -config spec.cfg -workers auto -cleanup spec.tla

iron:
	@irontla -config spec.cfg spec.tla

warp:
	@warpspec check spec.tla spec.cfg

atomic:
	@java -XX:+UseParallelGC -cp ../../tla2tools.jar pcal.trans atomic.tla
	@../../bin/tlafmt --in-place atomic.tla
	@java -XX:+UseParallelGC -cp ../../tla2tools.jar tlc2.TLC -config atomic.cfg -workers auto -cleanup atomic.tla

atomic-iron:
	@irontla -config atomic.cfg atomic.tla

atomic-warp:
	@warpspec check atomic.tla atomic.cfg

simple:
	@java -XX:+UseParallelGC -cp ../../tla2tools.jar pcal.trans simple.tla
	@../../bin/tlafmt --in-place simple.tla
	@java -XX:+UseParallelGC -cp ../../tla2tools.jar tlc2.TLC -config simple.cfg -workers auto -cleanup simple.tla

simple-iron:
	@irontla -config simple.cfg simple.tla

simple-warp:
	@warpspec check simple.tla simple.cfg

simple-async:
	@java -XX:+UseParallelGC -cp ../../tla2tools.jar pcal.trans async.tla
	@../../bin/tlafmt --in-place async.tla
	@java -XX:+UseParallelGC -cp ../../tla2tools.jar tlc2.TLC -config async.cfg -workers auto -cleanup async.tla

simple-async-iron:
	@irontla -config async.cfg async.tla

simple-async-warp:
	@warpspec check async.tla async.cfg
